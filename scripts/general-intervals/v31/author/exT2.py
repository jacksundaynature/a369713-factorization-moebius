"""moves.md, Example 36.12: a class uuv common to all realizations, overlapped by no other class, whose rewriting changes the diagram."""
from crit import *
g=(7,7,23);A=Diag((7,)*4+(10,)*5+(23,),(27,37,37));C=Diag((7,)*5+(10,)*5+(23,),(14,30,27,37));e=frozenset()
print('A',len(A.D),A.R,'fibres',len(A.fib),'| C1',len(C.D),C.R,'fibres',len(C.fib),'isomorphisms',len(isos(A,C,5)))
for F in A.fib.values():
    for f in F:
        for h in F:
            if f<h and f not in A.R and h not in A.R:
                r=lambda k:T(m for m in k if contains(g,m))
                if r(f)!=r(h): print('U2 fails',f,h,[tuple(map(sum,x)) for x in(f,h)])
