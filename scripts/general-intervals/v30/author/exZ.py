"""moves.md, Example 35.14: a one-sided move (N*) with T3b that is no single (B')."""
from crit import *
A=Diag((16,)*4+(27,)*6+(38,),(54,54,75,81));B=Diag((16,)*5+(27,)*6+(38,),(32,54,54,59,81))
X=frozenset({(16,16,16),(16,16,16,27)});e=frozenset();print(len(A.D),len(B.D),A.R,B.R,'hypstar',hypstar(A,X))
a={f:eX(f,X) for f in A.D};L=isos(A,B,100);print('expansion is an isomorphism of diagrams',a in L,'of',len(L))
print('isform',isform(A,B,a,X,e,{g:g for g in A.M-X}));S,S1=Sys(A,e),Sys(B,e)
print('bprime',bprime(S,S1,a),'crit',crit(S,S1,a)[:2]);print('all isomorphisms: crit',[crit(S,S1,b)[0] for b in L]);print('units of A',allunits(S))
