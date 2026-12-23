"""Two small examples from ANS-376 Section 2 and ANS-375 Section 5, recomputed for Section 35."""
from crit import *
e=frozenset()
A,B=Diag((1,1,3),(5,)),Diag((1,1,1,3),(2,4))
L=isos(A,B,100);S0,S1=Sys(A,e),Sys(B,e);g=(1,1,3);SX=Sys(A,frozenset({g}))
print('ex1',len(A.D),len(B.D),A.R,B.R,'isos',len(L))
for a in L: print('  ',{k:v for k,v in a.items()},crit(S0,S1,a),crit(SX,S1,{SX.e[f]:S1.e[a[f]] for f in A.D}))
P=Diag((3,7,12,12,12,12,13),(19,25,27));print('ex2',len(P.D),P.R)
sw={(3,12):(12,13),(12,13):(3,12)};g=(3,12,12)
al={f:cX(T(sw.get(m,m) for m in eX(f,{g})),{g}) for f in P.D}
S=Sys(P,e);print('bij',set(al.values())==set(P.D),'order',all({al[x] for x in lcov(f)}==set(lcov(al[f])) for f in P.D),'equiv classes',len({P.val[f] for f in P.D}))
print('canon',canon(P,P,al)[:2],'hyp',hypstar(P,{g}),'crit',crit(S,S,al))
