import pickle
from lib import *; from moveN import *
from collections import Counter
L=pickle.load(open('L18.pkl','rb'));n=0;bad=0;h={}
for k,m,cl,_ in L[1:]:
    A=Diag(*cl[0][0]);B=Diag(*cl[1][0])
    for a in isos(A,B,200000):
        X,X1,_=canon(A,B,a)
        for P,S in((A,X),(B,X1)):
            for R in P.R:
                c=sum(g in S for g in R)
                if c:
                    h[c]=h.get(c,0)+1;n+=(c==2);e=eX(R,S);bad+=c==2 and not(len(R)==4 and len(set(e))==6 and all(len(g)==2 for g in e))
print("realizations by number of expanded classes",h,"; with two:",n,"not two uuv + two pairs -> six distinct pairs:",bad)
