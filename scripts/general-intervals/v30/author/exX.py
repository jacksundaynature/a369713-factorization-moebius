"""moves.md, Example 35.12: Example 34.10 presented with singleton-pair units only."""
from combo import *
P=Diag((2,2,2,7,7,12),(16,16));X=frozenset({(2,2,12),(2,7,7)});S=Sys(P,X)
u={(2,2):(2,7),(2,7):(2,2),(2,12):(2,12),(7,7):(7,7)}
print('families',len(P.D),'groups of the rewritten system',sorted(S.M),'hypstar',hypstar(P,X))
print('units',{m:isunit(S,(m,)) for m in u})
a={f:cX(T(u[m] for m in eX(f,X)),X) for f in P.D}
R=set(P.R)
print('bijection',set(a.values())==P.D if isinstance(P.D,set) else set(a.values())==set(P.D),'realizations',all((f in R)==(a[f] in R) for f in a))
print('order',all({a[h] for h in lcov(f) if h in P.D}=={h for h in lcov(a[f]) if h in P.D} for f in P.D))
print('equivalence',all((P.val[f]==P.val[h])==(P.val[a[f]]==P.val[a[h]]) for f in P.D for h in P.D if f not in R and h not in R))
print("single (B')",bprime(Sys(P,frozenset()),Sys(P,frozenset()),a))
