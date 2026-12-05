import sys
from collections import defaultdict
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
bad=0; n=0
for K in range(3,23):
    F,mu=moebius([K]); P=[[x[0] for x in f] for f in F]
    for v in range(2,K+1):
        S=defaultdict(int); cnt=defaultdict(int)
        for p,m in zip(P,mu):
            j=sum(x//v for x in p); S[j]+=m; cnt[j]+=1
        for j in S:
            n+=1
            if S[j]!=0: bad+=1; print("nonzero",K,v,j,S[j])
print("strata checked",n,"nonzero",bad)
