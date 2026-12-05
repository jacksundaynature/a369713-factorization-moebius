import sys, itertools, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f if v[0]>=2],reverse=True)):m for f,m in zip(F,mu)}
def bumps(nu):
    c=collections.Counter(nu); keys=sorted(c); out=set()
    for xs in itertools.product(*[range(c[p]+1) for p in keys]):
        if not any(xs): continue
        bumped=[p for p,x in zip(keys,xs) if x]
        if any(p+1 in bumped for p in bumped): continue
        y=[]
        for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
        out.add(tuple(sorted(y,reverse=True)))
    return out
ok=bad=0; badex=[]
for nu,m in MU.items():
    if not nu or K-sum(nu)<2 or len(nu)<2: continue
    if sum(nu)+2>K or (len(nu)==0): continue
    pred=-sum(MU.get(y,0) for y in bumps(nu) if sum(y)<=K)
    # exclude top (K,) from survivors: bumps keep length>=2 so fine
    if pred==m: ok+=1
    else:
        bad+=1
        if len(badex)<8: badex.append((nu,m,pred))
print(K,"cores where merged survivors cancel:",ok,"not:",bad,badex)
