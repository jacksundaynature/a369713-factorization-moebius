"""Definitions-only library: pairs (W,y), realizations, families D, equivalence, diagram isomorphisms."""
import itertools
from collections import Counter,defaultdict
T=lambda s:tuple(sorted(s))
def minus(a,b): return T((Counter(a)-Counter(b)).elements())
_s={}
def subs(g):
    if g not in _s:
        o={()}
        for v in g: o|={T(s+(v,)) for s in o}
        _s[g]=o
    return _s[g]
def contains(a,b): return not Counter(b)-Counter(a)        # b inside a
def reals(W,y):
    out=set()
    def go(W,y,acc):
        if not y:
            if not W: out.add(T(acc))
            return
        s=y[-1]
        for g in subs(W):
            if len(g)>1 and sum(g)==s: go(minus(W,g),y[:-1],acc+[g])
    go(T(W),T(y),[]);return sorted(out)
_p={}
def packs(g):
    if g not in _p:
        o={()}
        for a in subs(g):
            if len(a)>=2:
                for f in packs(minus(g,a)): o.add(T(f+(a,)))
        _p[g]=o
    return _p[g]
def down(R):
    o=set()
    for ch in itertools.product(*[packs(g) for g in R]): o.add(T(sum(ch,())))
    return o
def lcov(f):
    out=set();f=list(f)
    for i,g in enumerate(f):
        r=f[:i]+f[i+1:]
        if len(g)==2: out.add(T(r));continue
        for v in set(g): out.add(T(r+[minus(g,(v,))]))
        if len(g)>=4:
            for a in subs(g):
                if 2<=len(a)<=len(g)-2: out.add(T(r+[a,minus(g,a)]))
    return out
rank=lambda f:sum(len(g)-1 for g in f)
class NotFaithful(Exception): pass
class Diag:
    """diagram of a REDUCED SUM-FREE pair; raises NotFaithful otherwise (reals() lists only classes with >=2 elements,
    which is complete only if y and W have no common value)"""
    def __init__(s,W,y):
        if set(W)&set(y): raise NotFaithful('y meets W')
        s.W,s.y=T(W),T(y);s.R=reals(W,y);s.B=[down(r) for r in s.R];s.D=set().union(*s.B)
        s.val={f:T(list(minus(s.W,sum(f,())))+[sum(g) for g in f]) for f in s.D}
        s.fib=defaultdict(list)
        for f,v in s.val.items(): s.fib[v].append(f)
        s.M={g for f in s.D for g in f}
        if not s.R or any(sum(g) in set(s.W) for g in s.M): raise NotFaithful('not sum-free')
        s.N=sorted(s.D,key=lambda f:(rank(f),f));s.ix={f:i for i,f in enumerate(s.N)}
        n=len(s.N);F=[v for v,k in s.fib.items() if len(k)>1];s.n=n+len(F)
        s.lc=[[s.ix[h] for h in lcov(f)] for f in s.N]+[[s.ix[f] for f in s.fib[v]] for v in F]
        s.uc=[[] for _ in range(s.n)]
        for i,L in enumerate(s.lc):
            for j in L: s.uc[j].append(i)
        s.c0=[rank(f) for f in s.N]+[99]*len(F)
def isos(A,B,limit=10**6):
    """all isomorphisms of the diagrams (families D and fibres), as dicts family->family"""
    if A.n!=B.n or Counter(A.c0)!=Counter(B.c0): return []
    res=[]
    def ref(a,b):
        while True:
            fa=[(a[i],T(a[j] for j in A.lc[i]),T(a[j] for j in A.uc[i])) for i in range(A.n)]
            fb=[(b[i],T(b[j] for j in B.lc[i]),T(b[j] for j in B.uc[i])) for i in range(B.n)]
            if Counter(fa)!=Counter(fb): return None,None
            ks={k:n for n,k in enumerate(sorted(set(fa)))};na=[ks[k] for k in fa];nb=[ks[k] for k in fb]
            if len(ks)==len(set(a)): return na,nb
            a,b=na,nb
    def go(a,b):
        if a is None or len(res)>=limit: return
        if len(set(a))==len(a):
            iv={c:i for i,c in enumerate(b)};m=[iv[c] for c in a]
            if all({m[j] for j in A.lc[i]}==set(B.lc[m[i]]) for i in range(A.n)): res.append({A.N[i]:B.N[m[i]] for i in range(len(A.N))})
            return
        cl=defaultdict(list)
        for i,c in enumerate(a): cl[c].append(i)
        k=min((c for c in cl if len(cl[c])>1),key=lambda c:len(cl[c]));i=cl[k][0]
        for j in [j for j in range(B.n) if b[j]==k]:
            x=list(a);z=list(b);x[i]=z[j]=max(a)+1;go(*ref(x,z))
    go(*ref(A.c0,B.c0));return res
def overlap(g,h): return sum((Counter(g)&Counter(h)).values())>=2
