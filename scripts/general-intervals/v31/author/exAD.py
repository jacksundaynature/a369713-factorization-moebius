"""moves.md, Example 36.11: (C2) fails only because another class has the sum of g; a local gluing removes this."""
from crit import *
from repl2 import separated
base=[1600]*4+[2700]*6+[3800]
A=Diag(T(base+[3701,3799]),(5400,5400,7500,7500,8100));A1=Diag(T(base+[3701,3805]),(5400,5400,7500,7506,8100))
B=Diag(T(base+[1600,3701,3799]),(3200,5400,5400,5900,7500,8100));B1=Diag(T(base+[1600,3701,3805]),(3200,5400,5400,5900,7506,8100))
e=frozenset();g=(1600,1600,1600,2700)
def glu(P,Q):
    r=lambda k:T(3805 if x==3799 else x for x in k);a={f:T(r(m) for m in f) for f in P.D}
    return set(a.values())==set(Q.D) and {frozenset(a[f] for f in F) for F in P.fib.values()}=={frozenset(F) for F in Q.fib.values()} and all({a[x] for x in lcov(f)}==set(lcov(a[f])) for f in P.D)
print('gluings',glu(A,A1),glu(B,B1));print('separated in A',bool(separated(A,g,1600,2700,3)),'in A1',bool(separated(A1,g,1600,2700,3)))
Q=separated(A1,g,1600,2700,3);print('result is B1',(Q.W,Q.y)==(B1.W,B1.y))
L=isos(A,B,1000);S,S1=Sys(A,e),Sys(B,e);print('isomorphisms A->B',len(L),"single (B')",sum(crit(S,S1,a)[0] for a in L))
