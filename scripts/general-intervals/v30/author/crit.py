"""moves.md, Theorems 35.4 and 35.5: criterion for 'the isomorphism b of the systems S -> S1 is a single (B')' by the pair graph; no enumeration of units."""
from combo import *
from itertools import combinations
def pairs(g): return {T(c) for c in combinations(g,2)}
def crit(S,S1,b):
    """returns (answer, reason, list of (V,V'))"""
    ib={v:k for k,v in b.items()}
    CA={C for R in S.Rs for C in R};CB={C for R in S1.Rs for C in R}
    par={}
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    for s,Cs in ((0,CA),(1,CB)):
        for C in Cs:
            par.setdefault((s,C),(s,C))
            for p in pairs(C):
                k=('p',p if s==0 else ib[(p,)][0]);par.setdefault(k,k)
                x,y=fd((s,C)),fd(k)
                if x!=y: par[x]=y
    bad=[g for g in S.M if len(b[(g,)])!=1];bad1=[h for h in S1.M if len(ib[(h,)])!=1]
    comps={fd(('p',next(iter(pairs(g))))) for g in bad}|{fd(('p',ib[(next(iter(pairs(h))),)][0])) for h in bad1}
    out=[];ans=True;why='ok'
    for k in comps:
        parts={T(C for C in R if fd((0,C))==k) for R in S.Rs};parts.discard(())
        if len(parts)!=1: return False,'occurrence',[]
        V=parts.pop();V1=b[V]
        full={(),V}
        for fs in S.fib:
            rs={restr(f,V) for f in fs}
            if len(rs)>1 and not rs<=full: ans=False;why='U2';break
        out.append((V,V1))
        if not ans: return False,why,out
    return ans,why,out
