import sys, functools, collections, math
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
def parts(n, m=None, mn=2):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),mn-1,-1):
        for r in parts(n-p,p,mn): yield (p,)+r
E=[y for s in range(0,K+1) for y in parts(s)]
@functools.lru_cache(None)
def packs(items,bins):
    items=tuple(sorted(items,reverse=True))
    def rec(i,load):
        if i==len(items): return True
        seen=set()
        for j,b in enumerate(bins):
            if load[j]+items[i]<=b and (b-load[j]) not in seen:
                seen.add(b-load[j]); load[j]+=items[i]
                if rec(i+1,load): load[j]-=items[i]; return True
                load[j]-=items[i]
        return False
    return rec(0,[0]*len(bins))
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f if v[0]>=2],reverse=True)):m for f,m in zip(F,mu)}
top=(K,)
def surv(y):
    A=tuple(sorted(list(y)+[2],reverse=True))
    return [z for z in E if z!=y and z!=top and sum(z)>=sum(y) and packs(y,z) and not packs(A,z) and not (z==y)]
order=sorted(E,key=lambda y:(sum(y),-len(y)))
term=lambda y: K-sum(y)<=1
maxH=0; bad=0
for nu in E:
    if term(nu) or nu==top or len(nu)==0: continue
    H=collections.defaultdict(int); H[nu]=1
    for y in order:
        if H[y]==0 or term(y): continue
        for z in surv(y): H[z]-=H[y]
    # identity: mu(nu) = sum_{terminal z} H(nu,z) mu(z)   (top (K,) excluded from survivors; A=(K) case only if y empty)
    val=sum(H[z]*MU.get(z,0) for z in H if term(z))
    if val!=MU.get(nu,0): bad+=1
    m=max(abs(H[z]) for z in H if term(z)) if any(term(z) for z in H) else 0
    maxH=max(maxH,m)
print(K,"identity failures",bad,"max|H| (to terminal)",maxH)
