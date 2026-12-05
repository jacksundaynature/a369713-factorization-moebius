import sys, random
from wsum import bumps
import collections
def run(nu,K,C):
    W=collections.defaultdict(int); W[nu]=1; s0=sum(nu)
    lay=collections.defaultdict(set); lay[s0].add(nu); tot=0.0; pm=0.0
    for s in range(s0,K+1):
        for y in lay[s]:
            w=W[y]
            if w==0: continue
            r=abs(w)/C**(s-s0); tot+=r; pm=max(pm,r)
            if K-s<=1: continue
            for z in bumps(y,K): W[z]-=w; lay[sum(z)].add(z)
    return tot,pm
K=int(sys.argv[1])
for C in [1.5,2.0,2.5,3.0]:
    for nu in [(2,)*6,(3,)*5,(4,3,2),(5,4,3,2),(6,5,4,3,2),(4,4,3,3,2,2),(5,3,3,2,2,2)]:
        if sum(nu)>K-2: continue
        t,p=run(nu,K,C); print(C,nu,"sum %.3g pmax %.3g"%(t,p))
