"""Independent definitions and referee computations for REQ-361."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations
import json, pickle, time

canon=lambda xs: tuple(sorted(xs))
def sub(a,b):
    c=Counter(a); c.subtract(b)
    assert min(c.values(),default=0)>=0
    return tuple(sorted(c.elements()))
def inside(a,b): return not (Counter(a)-Counter(b))
def overlap(a,b): return sum((Counter(a)&Counter(b)).values())>=2
@lru_cache(None)
def subsets(a):
    c=sorted(Counter(a).items())
    return tuple(tuple(x for (x,_),n in zip(c,ns) for _ in range(n))
                 for ns in product(*(range(n+1) for _,n in c)))
@lru_cache(None)
def partial(a):
    # Choose groups in nondecreasing order; unused elements remain singletons.
    gs=sorted(g for g in subsets(a) if len(g)>=2)
    out={()}
    def rec(rem,start,f):
        for i in range(start,len(gs)):
            g=gs[i]
            if inside(g,rem):
                h=f+(g,);out.add(h);rec(sub(rem,g),i,h)
    rec(a,0,())
    return frozenset(out)
def branch(r):
    z={()}
    for g in r: z={canon(f+h) for f in z for h in partial(g)}
    return z

def realizations(w,y):
    by={t:tuple(g for g in subsets(w) if len(g)>=2 and sum(g)==t) for t in set(y)}
    @lru_cache(None)
    def rec(rem,ys):
        if not ys:return frozenset([()]) if not rem else frozenset()
        z=set()
        for g in by[ys[0]]:
            if inside(g,rem):z.update(canon((g,)+h) for h in rec(sub(rem,g),ys[1:]))
        return frozenset(z)
    return sorted(rec(w,canon(y)))

@lru_cache(None)
def covers(f):
    z=set()
    for i,g in enumerate(f):
        rest=f[:i]+f[i+1:]
        if len(g)==2:z.add(rest);continue
        for x in set(g):z.add(canon(rest+(sub(g,(x,)),)))
        for h in subsets(g):
            if 2<=len(h)<=len(g)-2:z.add(canon(rest+(h,sub(g,h))))
    return frozenset(z)
def rank(f):return sum(len(g)-1 for g in f)
def packs(f,h):
    # Assign whole source groups into target groups with residual capacities.
    @lru_cache(None)
    def go(i,rem):
        if i==len(f):return True
        g=f[i]
        return any(go(i+1,canon(rem[:j]+(sub(t,g),)+rem[j+1:])) for j,t in enumerate(rem) if inside(g,t))
    return go(0,canon(h))

class Diagram:
    def __init__(self,w,y):
        self.w=canon(w);self.y=canon(y);self.rs=realizations(self.w,self.y)
        assert self.rs and not(set(w)&set(y))
        self.d=set().union(*(branch(r) for r in self.rs))
        self.groups={g for f in self.d for g in f}
        assert not any(sum(g) in w for g in self.groups)
        self.fib=defaultdict(list)
        for f in self.d:self.fib[self.value(f)].append(f)
        self.nodes=sorted(self.d,key=lambda f:(rank(f),f));self.ix={f:i for i,f in enumerate(self.nodes)}
        self.lo=[[self.ix[h] for h in covers(f)] for f in self.nodes]
        self.colors=[rank(f) for f in self.nodes]
        for fs in self.fib.values():
            if len(fs)>1:self.lo.append([self.ix[f] for f in fs]);self.colors.append(-1)
        self.up=[[] for _ in self.lo]
        for i,ls in enumerate(self.lo):
            for j in ls:self.up[j].append(i)
    def value(self,f):return canon(sub(self.w,tuple(x for g in f for x in g))+tuple(map(sum,f)))
    def summary(self):return {'D':len(self.d),'I':len(self.fib),'realizations':len(self.rs),'groups':len(self.groups)}

def isomorphisms(a,b):
    if len(a.lo)!=len(b.lo):return []
    n=len(a.lo);out=[];calls=0
    def refine(ca,cb):
        while True:
            sa=[(ca[i],tuple(sorted(ca[j] for j in a.lo[i])),tuple(sorted(ca[j] for j in a.up[i]))) for i in range(n)]
            sb=[(cb[i],tuple(sorted(cb[j] for j in b.lo[i])),tuple(sorted(cb[j] for j in b.up[i]))) for i in range(n)]
            if Counter(sa)!=Counter(sb):return None
            ids={s:i for i,s in enumerate(set(sa))};aa=[ids[s] for s in sa];bb=[ids[s] for s in sb]
            if len(ids)==len(set(ca)):return aa,bb
            ca,cb=aa,bb
    def search(cs):
        nonlocal calls
        calls+=1
        if cs is None:return
        ca,cb=cs;aa=defaultdict(list);bb=defaultdict(list)
        for i,c in enumerate(ca):aa[c].append(i)
        for i,c in enumerate(cb):bb[c].append(i)
        ambiguous=[c for c,vs in aa.items() if len(vs)>1]
        if not ambiguous:
            m=[bb[c][0] for c in ca]
            assert all({m[j] for j in a.lo[i]}==set(b.lo[m[i]]) for i in range(n))
            out.append({f:b.nodes[m[i]] for i,f in enumerate(a.nodes)});return
        c=min(ambiguous,key=lambda c:len(aa[c]));i=aa[c][0]
        for j in bb[c]:
            x=ca.copy();y=cb.copy();x[i]=y[j]=max(ca)+1;search(refine(x,y))
    search(refine(a.colors,b.colors))
    return out

CORE_A=([13,15,17,17,18,18,32,51,53,54],[66,67,68,87])
CORE_B=([17,60,63,63,65,68,68,75,78,90],[143,150,153,201])
EX=([5]+[18]*4+[31]*5,[36,54,142])
EXP=([5]+[18]*4+[31]*6,[36,54,62,111])

def main():
    a,b=Diagram(*EX),Diagram(*EXP)
    maps=isomorphisms(a,b)
    print('exception',a.summary(),b.summary(),'isos',len(maps),flush=True)
    for i,m in enumerate(maps):
        ca=[g for g in a.groups if len(m[(g,)])!=1];ib={v:k for k,v in m.items()};cb=[g for g in b.groups if len(ib[(g,)])!=1]
        print('canonical',sorted(ca),sorted(cb),flush=True)
        print('31^3',m[((31,)*3,)],flush=True)
    c,d=Diagram(*CORE_A),Diagram(*CORE_B);ms=isomorphisms(c,d)
    print('core',c.summary(),d.summary(),'isos',len(ms),flush=True)
    pickle.dump((a,b,maps,c,d,ms),open('small.pkl','wb'))
    biga=Diagram([1000*x for x in CORE_A[0]]+EX[0],[1000*x for x in CORE_A[1]]+EX[1])
    bigb=Diagram([1000*x for x in CORE_B[0]]+EXP[0],[1000*x for x in CORE_B[1]]+EXP[1])
    print('big',biga.summary(),bigb.summary(),flush=True)
    bigmaps=isomorphisms(biga,bigb)
    print('big isos',len(bigmaps),flush=True)
    pickle.dump((biga,bigb,bigmaps),open('big.pkl','wb'))

if __name__=='__main__':main()
