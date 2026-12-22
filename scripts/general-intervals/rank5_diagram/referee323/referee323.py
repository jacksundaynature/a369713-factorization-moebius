#!/usr/bin/env python3
"""Independent finite audit from multiset partitions and elementary split edges.
No project scripts are imported. All tuples are sorted, including families.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, combinations, product
import argparse, json, random, time, signal

@lru_cache(None)
def subs(w):
    c=Counter(w); keys=tuple(sorted(c))
    return tuple(tuple(v for v,n in zip(keys,ns) for _ in range(n))
                 for ns in product(*(range(c[v]+1) for v in keys)))
def minus(w,v):
    c=Counter(w); c.subtract(v)
    if min(c.values(),default=0)<0: return None
    return tuple(sorted(c.elements()))
def fam(gs): return tuple(sorted(gs))
def content(f): return tuple(sorted(x for g in f for x in g))
def rank(f): return sum(len(g)-1 for g in f)
def sums(f): return tuple(sorted(map(sum,f)))
@lru_cache(None)
def covers(f):
    out=set()
    for g in set(f):
        rest=list(f); rest.remove(g)
        for a in subs(g):
            if not a or len(a)==len(g): continue
            b=minus(g,a)
            if a>b: continue
            out.add(fam(rest+[h for h in (a,b) if len(h)>1]))
    return frozenset(out)
@lru_cache(None)
def ideal(f):
    ans={f}; stack=[f]
    while stack:
        for z in covers(stack.pop()):
            if z not in ans: ans.add(z); stack.append(z)
    return frozenset(ans)

@lru_cache(None)
def partitions(w):
    if not w: return ((),)
    ans=set(); first=w[0]
    for g in subs(w):
        if len(g)<2 or first not in g: continue
        rem=minus(w,g)
        if len(rem)==1: continue
        for p in partitions(rem): ans.add(fam((g,)+p))
    return tuple(sorted(ans))

class Pair:
    def __init__(self,w,y,rs):
        self.w=w; self.y=y; self.rs=frozenset(rs)
        self.d=frozenset(z for r in rs for z in ideal(r))
        self.m=frozenset(g for z in self.d for g in z)
        self.sf=all(sum(g) not in w for g in self.m)
        if not self.sf: return
        self.r=len(w)-len(y)
        self.q={z:tuple(sorted(minus(w,content(z))+sums(z))) for z in self.d}
        nodes=sorted(set(self.q.values()), key=lambda v:(len(w)-len(v),v))
        self.nodes=nodes; self.ix={v:i for i,v in enumerate(nodes)}
        self.qi={z:self.ix[v] for z,v in self.q.items()}
        self.n=len(nodes); self.lo=[set() for _ in nodes]; self.up=[set() for _ in nodes]
        for z in self.d:
            for a in covers(z):
                u,v=self.qi[a],self.qi[z]; self.lo[v].add(u); self.up[u].add(v)
        self.ranks=[len(w)-len(v) for v in nodes]
        self.simple={self.qi[(g,)]:g for g in self.m}
        self.marks={}
        fibers=defaultdict(list)
        for z,v in self.qi.items():
            if rank(z)==3: fibers[v].append(z)
        for v,fs in fibers.items():
            if len(fs)!=2: continue
            fs.sort(key=lambda z:len(ideal(z)))
            if [len(ideal(z)) for z in fs]!=[6,10]: continue
            bs=ideal(fs[0]); atoms=[a for a in bs if rank(a)==1]
            cs=[a for a in bs if rank(a)==2]
            marked=[a for a in atoms if sum(a in ideal(t) for t in cs)==1]
            if len(atoms)==2 and len(marked)==1:
                self.marks[v]=self.qi[marked[0]]
        self.no_x=all(shape(g) not in {(2,1),(3,),(4,),(3,1),(4,1)} for g in self.m)
        self.key=(self.n,tuple(sorted((self.ranks[i],len(self.lo[i]),len(self.up[i])) for i in range(self.n))))
    def brief(self): return {'W':self.w,'y':self.y,'r':self.r,'P':self.n,'D':len(self.d),'realizations':len(self.rs)}

def shape(g): return tuple(sorted(Counter(g).values(),reverse=True))

def iso_iter(a,b,cap):
    """Joint color refinement then complete backtracking on Hasse graphs."""
    if a.key!=b.key: return
    ca=[(a.ranks[i],len(a.lo[i]),len(a.up[i])) for i in range(a.n)]
    cb=[(b.ranks[i],len(b.lo[i]),len(b.up[i])) for i in range(b.n)]
    while True:
        allc=sorted(set(ca+cb),key=repr); ids={v:i for i,v in enumerate(allc)}
        ca=[ids[x] for x in ca]; cb=[ids[x] for x in cb]
        if Counter(ca)!=Counter(cb): return
        na=[(ca[i],tuple(sorted(ca[j] for j in a.lo[i])),tuple(sorted(ca[j] for j in a.up[i]))) for i in range(a.n)]
        nb=[(cb[i],tuple(sorted(cb[j] for j in b.lo[i])),tuple(sorted(cb[j] for j in b.up[i]))) for i in range(b.n)]
        if len(set(na+nb))==len(set(ca+cb)): break
        ca,cb=na,nb
    domains={i:[j for j in range(b.n) if ca[i]==cb[j]] for i in range(a.n)}
    mapping={}; used=set(); count=0
    def dfs():
        nonlocal count
        if count>=cap: return
        if len(mapping)==a.n:
            count+=1; yield dict(mapping); return
        best=None; opts=None
        for i in range(a.n):
            if i in mapping: continue
            ds=[]
            for j in domains[i]:
                if j in used: continue
                if all(((k in a.lo[i])==(v in b.lo[j]) and (k in a.up[i])==(v in b.up[j])) for k,v in mapping.items()): ds.append(j)
            if not ds: return
            score=(len(ds),-sum(k in mapping for k in a.lo[i]|a.up[i]))
            if best is None or score<best: best=score; node=i; opts=ds
        for j in opts:
            mapping[node]=j; used.add(j)
            yield from dfs()
            used.remove(j); del mapping[node]
            if count>=cap: return
    yield from dfs()

def forced_gluing(a,b,beta):
    if any(beta[v] not in b.simple for v in a.simple) or any(v not in {beta[u] for u in a.simple} for v in b.simple): return False
    psi={g:b.simple[beta[v]] for v,g in a.simple.items()}
    def image(f): return fam(psi[g] for g in f)
    # Full principal ideals check all packings into each group, with multiplicities.
    for g,h in psi.items():
        if {image(f) for f in ideal((g,))} != set(ideal((h,))): return False
        for f in ideal((g,)):
            if {image(t) for t in covers(f)} != set(covers(image(f))): return False
    if {image(f) for f in a.rs} != set(b.rs): return False
    return all(image(f) in b.d and b.qi[image(f)]==beta[a.qi[f]] for f in a.d)

def nrow(f,w):
    """Explicit necessary-case table, independent of candidate generation."""
    c=content(f); gs=set(f); k=len(f)
    if len(gs)==1:
        g=next(iter(gs))
        if len(g)==2:
            u=minus(w,content(f[:-1]))
            if u is not None and len(u)<=2: return 'P'
        if len(set(g))==1:
            v=g[0]; m=len(g)
            if m==3 and w==c: return 'I'
            if w==tuple(sorted(c+(v,))): return 'II-power'
            u=minus(w,c)
            if m==3 and u is not None and len(u)==1: return 'II-triple'
            u=minus(w,minus(c,(v,))) if m==3 else None
            if u is not None and v not in u and len(u)<=2: return 'III-power'
        if shape(g)==(2,1):
            e=next(x for x,n in Counter(g).items() if n==2)
            if w==tuple(sorted(c+(e,))): return 'II-aab'
    vals=set(c)
    for v in vals:
        t=(v,v,v); p=(v,v)
        other=[g for g in gs if g not in (t,p)]
        base=minus(c,(v,))
        if base is None: continue
        u=minus(w,base)
        if u is None or v in u: continue
        if not other and t in gs and p in gs and not u: return 'III-powers'
        if any(len(g)!=2 or v not in g for g in other): continue
        xs={next(x for x in g if x!=v) for g in other}
        if t not in gs and p not in gs and len(xs)==2 and not u: return 'III-two-pairs'
        if t not in gs and p in gs and len(xs)==1 and not u: return 'III-cc-cx'
        if t in gs and p not in gs and len(xs)==1:
            x=next(iter(xs))
            if not u: return 'III-ccc-cx'
            if len(u)==1 and x+u[0]==2*v: return 'III-delta'
    return None

def almost(a):
    ds={f for f in a.d if rank(f)==a.r-1}; candidates=set()
    vals=sorted(set(a.w)); pairs=[g for g in a.m if len(g)==2]
    for f in ds:
        for g in pairs: candidates.add(fam(f+(g,)))
        for g in set(f):
            rest=list(f); rest.remove(g)
            for x in vals:
                h=tuple(sorted(g+(x,)))
                if h in a.m: candidates.add(fam(rest+[h]))
        for i,j in combinations(range(len(f)),2):
            h=tuple(sorted(f[i]+f[j]))
            if h in a.m: candidates.add(fam([g for q,g in enumerate(f) if q not in (i,j)]+[h]))
    bad=[]; rows=Counter(); num=0
    for f in candidates:
        if len(f)<2 or f in a.d or not covers(f)<=a.d: continue
        num+=1; row=nrow(f,a.w); rows[row or 'UNCLASSIFIED']+=1
        if row is None: bad.append(f)
    return num,rows,bad,len(candidates)

def make_pairs(maxval,maxn,minrank=3,maxrank=6):
    for n in range(minrank+1,maxn+1):
        for w in combinations_with_replacement(range(1,maxval+1),n):
            groups=defaultdict(list)
            for r in partitions(w):
                rk=rank(r)
                if minrank<=rk<=maxrank and all(sum(g) not in w for g in r): groups[sums(r)].append(r)
            for y,rs in groups.items():
                a=Pair(w,y,rs)
                if a.sf: yield a

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--maxval',type=int,default=4); ap.add_argument('--maxn',type=int,default=10); ap.add_argument('--seconds',type=int,default=540); ap.add_argument('--iso-cap',type=int,default=301); ap.add_argument('--mode',choices=['inventory','iso','target'],default='inventory'); ap.add_argument('--seed',type=int,default=323)
    ar=ap.parse_args(); started=time.monotonic(); out={'args':vars(ar),'pairs':Counter(),'lemma_n':Counter(),'rows':Counter(),'candidates':0,'isomorphisms':Counter(),'good_marked':Counter(),'good_unmarked':Counter(),'non_good':Counter(),'theorem2':Counter(),'auto_pairs':Counter(),'cross_pairs':Counter(),'capped':0,'failures':[]}; pool=defaultdict(list)
    def stop(sig,frame): raise TimeoutError
    signal.signal(signal.SIGALRM,stop); signal.alarm(ar.seconds)
    def check(a,b,be):
        r=a.r; out['isomorphisms'][r]+=1
        good=({be[v] for v in a.simple}==set(b.simple))
        marked=all(be[v] in b.marks and be[m]==b.marks[be[v]] for v,m in a.marks.items()) and len(a.marks)==len(b.marks)
        actual=forced_gluing(a,b,be)
        out['good_marked' if good and marked else 'good_unmarked' if good else 'non_good'][r]+=1
        if actual!=(good and marked): out['failures'].append({'theorem':1,'a':a.brief(),'b':b.brief(),'good':good,'marked':marked,'actual':actual})
        if a.no_x and b.no_x:
            out['theorem2'][r]+=1
            if not actual: out['failures'].append({'theorem':2,'a':a.brief(),'b':b.brief()})
    try:
        if ar.mode=='target':
            specs=[((1,3,3,3,5),(6,9)),((1,1,3,3,5),(6,7)),((1,3,3,3,3,3,5),(6,6,9)),((1,1,1,3,3,3,5),(2,6,9)),((1,3,3,3,5,20,20),(6,9,40)),((1,3,3,3,5,20,20,20),(6,9,60)),((1,3,3,3,5,20,20,20,20),(6,9,40,40)),((3,)*12,(6,)*6),((3,)*9,(9,)*3),((3,)*8,(12,12)),((3,)*7,(21,)),((11,12,13,14,15,16),(25,27,29)),((11,12,13,14,15,16,40,40),(25,27,29,80)),((11,12,13,14,15,16,40,40,40),(25,27,29,120))]
            source=[]
            for w,y in specs:
                rs=[f for f in partitions(w) if sums(f)==y]
                a=Pair(w,y,rs)
                if not a.sf: continue
                source.append(a)
        else: source=make_pairs(ar.maxval,ar.maxn)
        for a in source:
            out['pairs'][a.r]+=1
            if a.r>=5:
                num,rows,bad,cc=almost(a); out['lemma_n'][a.r]+=num; out['rows'].update(rows); out['candidates']+=cc
                if bad: out['failures'].append({'lemma':'N','a':a.brief(),'families':bad})
            if ar.mode=='inventory': continue
            # All automorphisms of every chosen presentation, up to stated cap.
            cnt=0
            for be in iso_iter(a,a,ar.iso_cap): check(a,a,be); cnt+=1
            out['auto_pairs'][a.r]+=1
            if cnt==ar.iso_cap: out['capped']+=1
            # First representative in each isomorphism class, with complete
            # enumeration up to cap for each cross-presentation comparison.
            bucket=pool[a.key]; matched=False
            for b in bucket:
                cnt=0
                for be in iso_iter(a,b,ar.iso_cap): check(a,b,be); cnt+=1
                if cnt:
                    out['cross_pairs'][a.r]+=1; matched=True
                    if cnt==ar.iso_cap: out['capped']+=1
                    break
            if not matched: bucket.append(a)
            if out['failures']: break
        out['complete']=True
    except TimeoutError:
        out['complete']=False
    out['elapsed_seconds']=round(time.monotonic()-started,3)
    out['class_representatives']=sum(map(len,pool.values()))
    print(json.dumps(out,sort_keys=True,indent=2),flush=True)
if __name__=='__main__': main()
