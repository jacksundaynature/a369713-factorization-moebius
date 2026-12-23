"""moves.md, Section 34, Open, item 1: non-(N*), non-(B') automorphisms of W={3^2,4^2,5^5}, y={8,11,20} that are (R) with T2 sets X,X'."""
from combo import *
from testP import adm
P=Diag((3,3,4,4,5,5,5,5,5),(8,11,20));e0=frozenset()
_,XA=adm(P);XA=[X for X in XA if all(shape(g) in('T2','T3a') for g in X)];S={X:Sys(P,X) for X in XA};S0=S[e0]
print(len(P.D),P.R,'XA',XA)
for a in isos(P,P,50):
    X0,X1,psi=canon(P,P,a)
    if all(shape(g) for g in X0|X1) and not(hypstar(P,X0)+hypstar(P,X1)) and isform(P,P,a,X0,X1,psi): continue
    if bprime(S0,S0,a)[0]: continue
    R=[(X,Y) for X in XA for Y in XA if bprime(S[X],S[Y],{S[X].e[f]:S[Y].e[a[f]] for f in P.D})[0]]
    print('---');print('X0',X0,'hyp',hypstar(P,X0));print('atoms moved',{g:a[(g,)] for g in P.M if a[(g,)]!=(g,)})
    print('realizations moved',{f:a[f] for f in P.R if a[f]!=f});print('R with',R,'no (B\'):',bprime(S0,S0,a)[1])
    for X,Y in R: print('units',bprime(S[X],S[Y],{S[X].e[f]:S[Y].e[a[f]] for f in P.D})[1])
