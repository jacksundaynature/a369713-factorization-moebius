import sys, time
from core import Shape, partitions
import brute
from math import factorial
bad=0
for n in range(1,int(sys.argv[1])+1):
    for lam in partitions(n):
        t=time.time()
        S=Shape(lam); C=S.C(S.bottom); b=S.chain_counts(); N=S.n_elements()
        Nb,Cb,bb,mub=brute.analyse(lam)
        mu=sum(v*(-1)**i for i,v in enumerate(b))
        ok=(N,C,b,mu)==(Nb,Cb,bb,mub) and b[-1]==C
        if not ok: bad+=1
        print(n,lam,N,C,mu,ok,round(time.time()-t,1),flush=True)
print("mismatches",bad)
