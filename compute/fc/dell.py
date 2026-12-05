import sys, math, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
betas=[2.0,2.5,math.e]
D={b:collections.defaultdict(float) for b in betas}
arg={}
for K in range(4,int(sys.argv[1])+1):
    F,mu=moebius([K])
    for f,m in zip(F,mu):
        p=[v[0] for v in f]; core=[v for v in p if v>=2]; mm=p.count(1); l=len(core)
        if l==0 or m==0: continue
        for b in betas:
            r=abs(m)/b**mm
            if r>D[b][l]: D[b][l]=r; arg[(b,l)]=(tuple(sorted(core,reverse=True)),mm,m)
for b in betas:
    print("beta",round(b,3),{l:(round(D[b][l],2)) for l in sorted(D[b])})
for l in range(1,12):
    if (math.e,l) in arg: print(l,arg[(math.e,l)])
