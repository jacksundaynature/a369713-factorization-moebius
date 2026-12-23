"""moves.md, Example 35.13 (ANS-374, Section 6, by Codex): 80 families, a move (R) with (Q_U), a unit map that is not member by member; recomputed with crit()."""
from crit import *
g=(1,1,3);L=(100,)*4;S=(10000,30000);H=(10**6,3*10**6);P=(7,11);V=(10**6,10**6+1);h=(10**8,10**8,3*10**8)
mk=lambda R:Diag(T(sum(R,())),T(sum(c) for c in R))
A,B=mk([g,L,S,H]),mk([P,L,V,h]);l2,l3=(100,)*2,(100,)*3;psi={(1,3):V,S:(10**8,10**8),H:(10**8,3*10**8),(1,1):P}
def al(f):
    k=list(eX(f,{g}));o=[psi[m] for m in k if m in psi];r=T(m for m in k if m not in psi)
    r={(l3,):(l2,l2),(l2,l2):(l3,)}.get(r,r);return cX(T(o+list(r)),{h})
a={f:al(f) for f in A.D};print(len(A.D),len(B.D),A.R,B.R,'bijection',set(a.values())==set(B.D))
print('order',all({a[x] for x in lcov(f) if x in A.D}=={x for x in lcov(a[f]) if x in B.D} for f in A.D))
print('fibres',all(len({B.val[a[f]] for f in fs})==1 for fs in A.fib.values()) and len(A.fib)==len(B.fib))
print('hypstar',hypstar(A,{g}),hypstar(B,{h}));X,Y,_=canon(A,B,a);print('canonical',sorted(X),sorted(Y),hypstar(A,X))
e=frozenset();print("(B')",crit(Sys(A,e),Sys(B,e),a));SX,SY=Sys(A,frozenset({g})),Sys(B,frozenset({h}));b={SX.e[f]:SY.e[a[f]] for f in A.D};print('(R)',crit(SX,SY,b))
print('old unit',isunit(SX,((1,1),L)),isunit(SY,(P,L)),b[T(((1,1),L))])
