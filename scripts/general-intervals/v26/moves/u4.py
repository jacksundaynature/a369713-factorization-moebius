"""the six two-realization pairs without a move (N*) found by pairtest2.py: is some isomorphism a (B') with the non-group elements as units?"""
from units import *; from moveN import *
f=[((1,9,9,17,17,38,38,38,38),(18,35,152),(1,5,5,9,9,11,11,11,11,11),(10,19,22,33)),
((2,10,10,13,13,13,13,13,13,18),(20,26,33,39),(6,6,6,6,6,7,7,8,19),(14,24,33)),
((1,5,5,5,8,8,8,8,8,9),(10,15,16,24),(6,8,8,8,10,10,10,10,10),(16,24,40)),
((17,)*6+(31,33,33,35),(34,51,66,83),(4,7,8,8,8,8,8,11,11),(15,26,32)),
((7,7,9,9)+(11,)*6,(18,22,25,33),(5,5,6,6,7,7,7,7,7),(12,17,28)),
((7,)*6+(9,9,9,11),(14,18,21,27),(4,6,6,6,8,8,8,8,8),(12,18,32))]
for q in f:
    A=Diag(q[0],q[1]);B=Diag(q[2],q[3]);I=isos(A,B,3000);n=0
    for a in I:
        ia={v:u for u,v in a.items()};X,X1,psi=canon(A,B,a)
        UA=[(g,) for g in X]+[ia[(g,)] for g in X1];UB=[a[u] for u in UA]
        ok=all(isunit(A,u) for u in UA) and all(isunit(B,u) for u in UB)
        ins=lambda g:any(contains(E,g) for U in UA for E in U)
        if ok:
            for h in A.D:
                k=[g for g in h if not ins(g)];ps=[T(g for g in h if any(contains(E,g) for E in U)) for U in UA]
                if T(sum(ps,())+T(k))!=h or any(g in X or g not in psi for g in k) or T(sum((a[p] for p in ps),())+tuple(psi[g] for g in k))!=a[h]: ok=False;break
        n+=ok
    print(q,'isos',len(I),"(B')",n)
