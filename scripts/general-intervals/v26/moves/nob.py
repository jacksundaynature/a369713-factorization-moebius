"""Is an isomorphism a (B')?  Necessary: every group not mapped to a group is contained in a class of some unit.  All units (all sub-multisets of realizations) are listed."""
import sys
from itertools import combinations
from lib import *; from moveN import *; from units import isunit
from runpairs import load
for kind,want in (('13',(1931716,415894)),('18',range(18))):
    for i,x,z in load(kind):
        if i not in want: continue
        A=Diag(*x);B=Diag(*z);u=[]
        for P in (A,B):
            c={T(s) for R in P.R for k in range(1,len(R)+1) for s in combinations(R,k)}
            u.append([U for U in c if isunit(P,U)])
        I=isos(A,B,200000);poss=0;hit=[0,0]
        for a in I:
            X,X1,_=canon(A,B,a);cov=[all(any(contains(E,g) for U in us for E in U) for g in S) for S,us in ((X,u[0]),(X1,u[1]))]
            poss+=all(cov)
        print(kind,i,'I',len(A.fib),'units',len(u[0]),len(u[1]),'isos',len(I),"isos for which (B') is not excluded",poss,flush=True)
        if kind=='13' and i==1931716: print(x,z,A.R,B.R,'units',u,sep='\n')
