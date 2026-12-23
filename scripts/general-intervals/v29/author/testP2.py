"""moves.md, 34.22: automorphisms of both sides of the 4 pairs of testP.py: single (R) for some admissible* X,X'?  What do the others do?"""
import sys
sys.argv=['x','none']
from testP import PA,adm
from combo import *
for q,(W,y,W1,y1) in enumerate(PA):
    for side,(V,z) in (('A',(W,y)),('B',(W1,y1))):
        A=Diag(V,z);G,XA=adm(A);S={X:Sys(A,X) for X in XA};au=list(isos(A,A,200));print('pair',q,side,V,z,'autos',len(au),'fams',len(A.D));print('   reals',A.R)
        for a in au:
            X0,X1,psi=canon(A,A,a)
            n0=all(shape(g) for g in X0|X1) and not(hypstar(A,X0)+hypstar(A,X1)) and isform(A,A,a,X0,X1,psi)
            hit=[(sorted(X),sorted(Y)) for X in XA for Y in XA if bprime(S[X],S[Y],{S[X].e[f]:S[Y].e[a[f]] for f in A.D})[0]]
            print('   N*' if n0 else '   not N*','R presentations',len(hit),{g:a[(g,)] for g in sorted(A.M,key=lambda g:(len(g),g)) if a[(g,)]!=(g,)},'perm of reals',[A.R.index(a[R]) for R in A.R])
