"""moves.md, Example 35.9 (1): one partial match, (*) on both sides, no single (B')."""
from combo import *
P=Diag((5,5,7,7,7,9,9,11),(18,21,21));S=Sys(P,frozenset());U=((5,5,11),(9,9));print(len(P.D),P.R)
for a in isos(P,P,50):
    X,Y,psi=canon(P,P,a)
    if (5,5,11) in X and (5,5,11) in Y: print(sorted(X),sorted(Y),'moved',{k:v for k,v in psi.items() if k!=v},'(N*)',not hypstar(P,X) and isform(P,P,a,X,Y,psi),bprime(S,S,a))
for fs in S.fib:
    r={restr(f,U) for f in fs}
    if len(r)>1 and not r<={(),T(U)}: print('U2 fails',[(f,restr(f,U)) for f in fs][:4])
