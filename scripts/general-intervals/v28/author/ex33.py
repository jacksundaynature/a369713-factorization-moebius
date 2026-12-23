"""Fixed examples of moves.md, Section 33, recomputed from the definitions (lib, moveN, combo)."""
from combo import *
def show(n,W,y):
    P=Diag(W,y); red=all(any(sum(c)==v and len(c)>1 for R in P.R for c in R) for v in y)
    print(n,'realizations',sorted(P.R),'groups',len(P.M),'families',len(P.D),'reduced',red,'sum-free',all(sum(g) not in W for g in P.M)); return P
X=frozenset({(1,1,1),(1,1,1,4)})
for n,a,b in (('nested',((1,1,1,4),(7,)),((1,1,1,1,4),(2,6))),('actual',((1,1,1,1,4,4),(5,7)),((1,1,1,1,1,4,4),(2,5,6)))):
    A,B=show(n+' A',*a),show(n+' B',*b)
    hit=[]
    for al in isos(A,B,200):
        X0,X1,psi=canon(A,B,al)
        if X0==X and not X1 and all(k==v for k,v in psi.items()): hit.append(isform(A,B,al,X0,X1,psi))
    print(n,'hypstar failures',hypstar(A,X),'isos with X, X1 empty, psi=id: is (N*)',hit)
    print(n,'classes overlapping 1114:',sorted({c for R in A.R for c in R if c!=(1,1,1,4) and overlap(c,(1,1,1,4))}))
E1=show('balance',(3,12,12,15,16,16,21,22,23),(24,35,38,43))
S=Sys(E1,frozenset()); print('units', [isunit(S,U) for U in (((3,16,16),),((12,12),(15,23)))])
E2=show('U2',(4,7,7,10,10,24,24,27),(14,44,55)); S=Sys(E2,frozenset()); g=(10,10,24)
print('U1 of g', all((g in R and sum(overlap(c,g) for c in R)==1) or not any(overlap(c,g) for c in R) for R in E2.R),'isunit',isunit(S,(g,)))
E3=show('crossing',(3,3,5,5,7),(10,13)); print('autos',sum(1 for _ in isos(E3,E3,100)))
