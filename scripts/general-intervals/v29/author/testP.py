"""moves.md, 34.22: all presentations as a move (R) of the 9 maps in 4 census pairs that classify() does not recognize.
X, X' run over ALL admissible* subsets of the shaped groups (T2,T3a,T3b,T4a), not only subsets of X_0, X_0'."""
import time,sys
from itertools import combinations
from combo import *
PA=[((30,30,34,34,34,34,34,51,51,51,72,180),(64,102,102,153,214),(6,6,6,10,10,10,15,15,15,24,60),(30,30,45,72)),
((30,48,48,72,73,73,73,108,111,111,111,114),(96,102,219,222,333),(16,20,20,20,21,44,44,44,72,72,72),(60,88,132,165)),
((24,24,24,29,29,29,29,43,43,43,57),(72,86,87,129),(43,43,43,43,43,48,48,48,81,81,81,114),(91,91,129,162,243)),
((5,5,5,5,8,8,8,12,12,12,19),(15,24,24,36),(48,48,74,74,74,108,111,111,111,111,111,114),(159,159,222,222,333))]
def adm(P):
    G=sorted(g for g in P.M if shape(g))
    return G,[frozenset(c) for n in range(len(G)+1) for c in combinations(G,n) if not hypstar(P,frozenset(c))]
for q,(W,y,W1,y1) in (enumerate(PA) if __name__=="__main__" else ()):
    if len(sys.argv)>1 and str(q) not in sys.argv[1:]: continue
    t=time.time();A,B=Diag(W,y),Diag(W1,y1);G,XA=adm(A);G1,XB=adm(B)
    SA={X:Sys(A,X) for X in XA};SB={X:Sys(B,X) for X in XB}
    print('pair',q,'shaped',len(G),len(G1),'admissible sets',len(XA),len(XB),flush=True)
    for a in isos(A,B,100):
        X0,X1,psi=canon(A,B,a)
        n0=all(shape(g) for g in X0|X1) and not(hypstar(A,X0)+hypstar(B,X1)) and isform(A,B,a,X0,X1,psi)
        if n0: continue
        hit=[];why=Counter()
        for X in XA:
            for Y in XB:
                b={SA[X].e[f]:SB[Y].e[a[f]] for f in A.D}
                ok,info=bprime(SA[X],SB[Y],b)
                if ok: hit.append((sorted(X),sorted(Y),info))
                else: why[info[0] if isinstance(info,tuple) else info]+=1
        print('  X0',sorted(X0),"X0'",sorted(X1),'presentations',len(hit),hit[:2],dict(why),flush=True)
    print('  time',round(time.time()-t,1),flush=True)
