"""Continuation of exAP.py: classification of the map, and a local gluing A -> A1 (new values) after which g is separated."""
from exAP import *
e=frozenset();S=Sys(A,e);print("single (B')",crit(S,S,a),round(time.time()-t0,1),flush=True)
X=frozenset({uuu,g});print('X admissible*',hypstar(A,X)==[]);SX=Sys(A,X)
print('(R) with X={uuu,g}, X\'=empty:',crit(SX,S,{SX.e[f]:a[f] for f in A.D}),round(time.time()-t0,1),flush=True)
new={38:3803,40:4019,43:4337,70:7043,76:7607,77:7741,114:11411,118:11813,119:11927,155:15511,116:11617,1009:100913,p:2001101,q:30000703}
r=lambda k:T(new[x] for x in k)
A1=Diag(r(A.W),T(sum(r(c)) for c in A.R[0]));gl={f:T(r(m) for m in f) for f in A.D}
print('A1 families',len(A1.D),'realizations',len(A1.R),'gluing',set(gl.values())==set(A1.D) and all({gl[x] for x in lcov(f)}==set(lcov(gl[f])) for f in A.D) and {frozenset(gl[f] for f in F) for F in A.fib.values()}=={frozenset(F) for F in A1.fib.values()},round(time.time()-t0,1),flush=True)
print('g separated in A1',bool(separated(A1,r(g),new[116],new[1009],3)),round(time.time()-t0,1))
