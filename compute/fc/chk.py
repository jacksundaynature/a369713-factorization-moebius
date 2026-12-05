import sys, itertools, math
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
def generic(nu,m):
    sums=sorted(sum(S) for r in range(1,len(nu)+1) for S in itertools.combinations(nu,r))
    return min(nu)>m and all(b-a>m for a,b in zip(sums,sums[1:]))
for K in range(int(sys.argv[1]),int(sys.argv[2])+1):
    F,mu=moebius([K]); ok=bad=0
    for f,v in zip(F,mu):
        p=[x[0] for x in f]; m=p.count(1); nu=[x for x in p if x>1]; l=len(nu)
        if l and generic(nu,m):
            pred=(-1)**(l+m-1)*math.factorial(l+m-1)//math.factorial(m)
            if pred==v: ok+=1
            else: bad+=1; print("BAD",nu,m,v,pred)
    print(K,"generic ok",ok,"bad",bad,flush=True)
