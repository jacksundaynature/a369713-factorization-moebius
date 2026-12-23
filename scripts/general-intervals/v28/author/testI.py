"""moves.md, Example 33.10: tiny instances with a crossing (g=ppq in R2, pp class of R4). List all diagram isomorphisms A->A and A->B for small B, classify by canonical X, X' and (N*)."""
import sys,random,time
from collections import Counter
from lib import *; from moveN import *
def info(A,B,a):
    X,X1,psi=canon(A,B,a);ok=not(hypstar(A,X)+hypstar(B,X1))
    return ok,sorted(X),sorted(X1),{R:a[R] for R in A.R}
A=Diag((3,3,5,5,7),(13,10))
print('A realizations',A.R)
for a in isos(A,A,1000):
    ok,X,X1,m=info(A,A,a);print('N*' if ok else '--','X',X,'X1',X1,'map',m)
