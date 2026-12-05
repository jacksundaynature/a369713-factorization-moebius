import sys, json
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
out={}
for K in range(2,int(sys.argv[1])+1):
    F,mu=moebius([K])
    d={tuple(sorted((v[0] for v in f),reverse=True)):m for f,m in zip(F,mu)}
    out[K]=[d[tuple([2]*a+[1]*(K-2*a))] for a in range(K//2+1)]
    json.dump(out,open('f2a1b.json','w'))
    print(K,out[K],flush=True)
