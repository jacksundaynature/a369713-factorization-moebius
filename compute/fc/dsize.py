import sys, math, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
D=collections.defaultdict(float)
for K in range(4,int(sys.argv[1])+1):
    F,mu=moebius([K])
    for f,m in zip(F,mu):
        p=[v[0] for v in f]; core=[v for v in p if v>=2]; mm=p.count(1)
        if not core or m==0: continue
        s=sum(core); r=abs(m)/math.e**mm
        D[s]=max(D[s],r)
print({s:round(math.log(D[s])/s,3) for s in sorted(D) if D[s]>0})
