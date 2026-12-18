"""Independent exact multiset interval engine; standard library only."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations
import sys
sys.setrecursionlimit(20000)

class Limit(Exception): pass

def sub(a,b):
    c=Counter(a)
    c.subtract(b)
    if any(v<0 for v in c.values()): return None
    return tuple(sorted(c.elements()))

def contained(a,b): return sub(b,a) is not None

@lru_cache(maxsize=40000)
def subsets(w, minimum=0):
    c=Counter(w); ks=sorted(c)
    return tuple(tuple(x for x,n in zip(ks,counts) for _ in range(n))
                 for counts in product(*(range(c[x]+1) for x in ks)) if sum(counts)>=minimum)

@lru_cache(maxsize=30000)
def partitions(w):
    """Unlabeled multiset partitions, including singleton classes."""
    if not w: return ((),)
    a=w[0]; result=set()
    for p in partitions(w[1:]):
        result.add(tuple(sorted(((a,),)+p)))
        for i,g in enumerate(p):
            result.add(tuple(sorted(p[:i]+p[i+1:]+(tuple(sorted(g+(a,))),))))
    return tuple(sorted(result))

class Poset:
    def __init__(self,nodes,down,ranks,colors=None):
        self.nodes=tuple(nodes); self.down=tuple(frozenset(s) for s in down)
        up=[set() for _ in nodes]
        for j,ds in enumerate(down):
            for i in ds: up[i].add(j)
        self.up=tuple(frozenset(s) for s in up)
        self.ranks=tuple(ranks)
        ct=Counter(ranks); self.profile=tuple(ct[i] for i in range(max(ranks,default=0)+1))
        self.colors=tuple(colors) if colors is not None else tuple(0 for _ in nodes)

def sum_candidates(w,targets):
    vals=sorted(set(w));ct=Counter(w);targets=set(targets);hi=max(targets,default=0)
    # Split near equal products of (multiplicity + 1).
    from math import prod
    cut=min(range(len(vals)+1),key=lambda k:abs(prod(ct[x]+1 for x in vals[:k])-prod(ct[x]+1 for x in vals[k:])))
    halves=[]
    for vs in (vals[:cut],vals[cut:]):
        sums=defaultdict(list)
        for cs in product(*(range(ct[x]+1) for x in vs)):
            sm=sum(x*n for x,n in zip(vs,cs))
            if sm<=hi:sums[sm].append(cs)
        halves.append(sums)
    left,right=halves;out=defaultdict(list)
    for target in targets:
        for sm,ls in left.items():
            rs=right.get(target-sm,())
            for a in ls:
                for b in rs:
                    cs=a+b;g=tuple(x for x,n in zip(vals,cs) for _ in range(n))
                    out[target].append((cs,g))
    return out

class Pair:
    def __init__(self,w,y):
        self.w=tuple(sorted(w)); self.y=tuple(sorted(y)); self.rank=len(w)-len(y)
        assert sum(w)==sum(y)
        self._realizations=None; self._groups=None; self._families=None; self._poset=None
    @property
    def realizations(self):
        if self._realizations is None:
            w,y=self.w,self.y
            vals=sorted(Counter(w)); counts=tuple(Counter(w)[x] for x in vals)
            cand=sum_candidates(w,y)
            @lru_cache(None)
            def rec(i,rem,prev):
                if i==len(y): return ((),) if not any(rem) else ()
                result=[]
                for cs,g in cand[y[i]]:
                    if y[i]==(y[i-1] if i else None) and g<prev: continue
                    if all(a<=b for a,b in zip(cs,rem)):
                        rr=tuple(b-a for a,b in zip(cs,rem))
                        for tail in rec(i+1,rr,g): result.append((g,)+tail)
                return tuple(result)
            self._realizations=tuple(sorted({tuple(sorted(r)) for r in rec(0,counts,())}))
        return self._realizations
    @property
    def groups(self):
        if self._groups is None:
            self._groups=frozenset(g for r in self.realizations for c in r for g in subsets(c,2))
        return self._groups
    @property
    def reduced(self): return bool(self.realizations) and not(set(self.w)&set(self.y))
    @property
    def sumfree(self): return not any(sum(g) in self.w for g in self.groups)
    def families(self,cap=300000):
        if self._families is None:
            fs=set()
            for r in self.realizations:
                opts=[tuple({tuple(g for g in p if len(g)>1) for p in partitions(c)}) for c in r]
                for ps in product(*opts):
                    fs.add(tuple(sorted(g for p in ps for g in p)))
                    if len(fs)>cap: raise Limit('family cap')
            self._families=fs
        return self._families
    def evaluate(self,f):
        return tuple(sorted(sub(self.w,tuple(x for g in f for x in g))+tuple(map(sum,f))))
    def fiber_profile(self):
        return tuple(sorted(Counter(Counter(self.evaluate(f) for f in self.families()).values()).items()))
    def poset(self,cap=50000):
        if self._poset is not None: return self._poset
        zs=set()
        for r in self.realizations:
            opts=[{tuple(sorted(map(sum,p))) for p in partitions(c)} for c in r]
            for ps in product(*opts):
                zs.add(tuple(sorted(x for p in ps for x in p)))
                if len(zs)>cap: raise Limit('element cap')
        nodes=sorted(zs,key=lambda z:(len(self.w)-len(z),z)); index={z:i for i,z in enumerate(nodes)}
        down=[set() for _ in nodes]
        for i,z in enumerate(nodes):
            for a,b in combinations(range(len(z)),2):
                zz=tuple(sorted(z[:a]+z[a+1:b]+z[b+1:]+(z[a]+z[b],)))
                j=index.get(zz)
                if j is not None: down[j].add(i)
        self._poset=Poset(nodes,down,[len(self.w)-len(z) for z in nodes])
        return self._poset
    def replace(self,g):
        c=Counter(g); u=max(c,key=c.get)
        return Pair(self.w+(u,),sub(self.y,(sum(g),))+(2*u,sum(g)-u))
    def candidates(self):
        return sorted({g for r in self.realizations for g in r if shape(g) is not None})
    def conditions(self,g):
        s=shape(g)
        if s is None: return False,False,False
        u,k,v=s
        c1=all(g in r and all(c.count(u)<=1 for c in subgroups_remove(r,g)) for r in self.realizations)
        typed=lambda h: contained(h,g) and h.count(u)>=2
        special={sum(h) for h in self.groups if typed(h)}
        c2=not any(sum(h) in special and not typed(h) for h in self.groups)
        q=self.replace(g)
        required=((u,u),sub(g,(u,)))
        def standard(r):
            rest=list(r)
            for h in required:
                if h not in rest: return False
                rest.remove(h)
            return all(h.count(u)<=1 for h in rest)
        c3=all(standard(r) for r in q.realizations) and not any(sum(h) in special and not typed(h) for h in q.groups)
        return c1,c2,c3

def subgroups_remove(r,g):
    a=list(r); a.remove(g); return tuple(a)

def shape(g):
    c=Counter(g)
    for u,k in c.items():
        if k in (3,4) and len(g)-k in (0,1):
            v=next((x for x in c if x!=u),None)
            return u,k,v
    return None

def refined_colors(a,b):
    ca=[(r,len(d),len(u),c) for r,d,u,c in zip(a.ranks,a.down,a.up,a.colors)]
    cb=[(r,len(d),len(u),c) for r,d,u,c in zip(b.ranks,b.down,b.up,b.colors)]
    def encode(x,y):
        ss={v:i for i,v in enumerate(sorted(set(x+y)))}
        return [ss[v] for v in x],[ss[v] for v in y]
    ca,cb=encode(ca,cb)
    while True:
        if Counter(ca)!=Counter(cb): return None
        xa=[(ca[i],tuple(sorted(ca[j] for j in a.down[i])),tuple(sorted(ca[j] for j in a.up[i]))) for i in range(len(ca))]
        xb=[(cb[i],tuple(sorted(cb[j] for j in b.down[i])),tuple(sorted(cb[j] for j in b.up[i]))) for i in range(len(cb))]
        da,db=encode(xa,xb)
        if Counter(da)!=Counter(db): return None
        if len(set(da))==len(set(ca)): return da,db
        ca,cb=da,db

def isomorphism(a,b,all_maps=False,limit=None):
    """Exact directed-cover-graph backtracking; no heuristic acceptance."""
    if a.profile!=b.profile or len(a.nodes)!=len(b.nodes): return [] if all_maps else None
    colors=refined_colors(a,b)
    if colors is None: return [] if all_maps else None
    ca,cb=colors; ac=defaultdict(list); bc=defaultdict(list)
    for i,c in enumerate(ca): ac[c].append(i)
    for i,c in enumerate(cb): bc[c].append(i)
    n=len(ca); mapping={}; used=set(); out=[]; steps=0
    for c,vs in ac.items():
        if len(vs)==1: mapping[vs[0]]=bc[c][0]; used.add(bc[c][0])
    def valid(i,j):
        for k in a.down[i]:
            if k in mapping and mapping[k] not in b.down[j]: return False
        for k in a.up[i]:
            if k in mapping and mapping[k] not in b.up[j]: return False
        for k,l in mapping.items():
            if (l in b.down[j])!=(k in a.down[i]) or (l in b.up[j])!=(k in a.up[i]): return False
        return True
    if any(not valid(i,j) for i,j in mapping.items()): return [] if all_maps else None
    def rec():
        nonlocal steps
        steps+=1
        if limit is not None and steps>limit: raise Limit('isomorphism search cap')
        if len(mapping)==n:
            mp=tuple(mapping[i] for i in range(n))
            assert all({mp[j] for j in a.down[i]}==set(b.down[mp[i]]) for i in range(n))
            out.append(mp); return not all_maps
        choice=None; choices=None
        for c,vs in ac.items():
            avail=[j for j in bc[c] if j not in used]
            for i in vs:
                if i in mapping: continue
                js=[j for j in avail if valid(i,j)]
                if not js: return False
                if choices is None or len(js)<len(choices): choice,choices=i,js
                if len(js)==1: break
            if choices is not None and len(choices)==1: break
        for j in choices:
            mapping[choice]=j; used.add(j)
            if rec(): return True
            used.remove(j); del mapping[choice]
        return False
    rec()
    return out if all_maps else (out[0] if out else None)
