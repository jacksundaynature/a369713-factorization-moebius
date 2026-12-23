"""For the (N*) isomorphisms: do the expanded groups give a system of units (Definition 19.1), i.e. is the isomorphism a (B') with units {g} <-> eps-image?"""
import sys,time
from collections import Counter
from lib import *; from moveN import *; from runpairs import load
def isunit(P,U):
    U=list(U);cU=Counter(U)
    for R in P.R:
        c=Counter(R)
        if not cU-c:
            if any(overlap(C,E) for C in (c-cU).elements() for E in U): return False
        elif any(overlap(C,E) for C in R for E in U): return False
    if not any(not cU-Counter(R) for R in P.R): return False
    res=lambda f:T(g for g in f if any(contains(E,g) for E in U));RS=set(P.R);full=((),T(U))
    for fs in P.fib.values():
        fs=[f for f in fs if f not in RS];rs={res(f) for f in fs}
        if len(rs)>1 and not rs<=set(full): return False
    return True
for kind in (sys.argv[1:] if __name__=="__main__" else []):
    for i,x,z in load(kind):
        A=Diag(*x);B=Diag(*z);st=Counter()
        for n,a in enumerate(isos(A,B,400)):
            X,X1,psi=canon(A,B,a);ia={v:u for u,v in a.items()}
            if hypstar(A,X)+hypstar(B,X1): continue
            # top-level expanded groups only (uuu inside uuuv belongs to the same unit)
            top=lambda S:[g for g in S if not any(g!=h and contains(h,g) for h in S)]
            UA=[(g,) for g in top(X)]+[ia[(g,)] for g in top(X1)];UB=[a[(g,)] for g in top(X)]+[(g,) for g in top(X1)]
            ok=all(isunit(A,U) for U in UA) and all(isunit(B,U) for U in UB) and not any(overlap(C,E) for L in (UA,UB) for s in range(len(L)) for t in range(s) for C in L[s] for E in L[t])
            if ok:   # the map is psi on the kernel plus a_j on the units
                res=lambda f,U:T(g for g in f if any(contains(E,g) for E in U))
                for f in A.D:
                    ker=T(g for g in f if not any(contains(E,g) for U in UA for E in U));parts=[res(f,U) for U in UA]
                    if T(sum(parts,())+ker)!=f or T(sum((a[p] for p in parts),())+tuple(psi[g] for g in ker))!=a[f]: ok=False;break
            st["(B') units" if ok else 'not units']+=1
        print(kind,i,'isos tested',n+1,dict(st),flush=True)
