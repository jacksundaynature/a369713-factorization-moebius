# mu_N(nu, w) by brute force on the N-poset: elements = partitions (parts >= 2) u with nu <=* u <=* w (packing order).
import sys
from functools import lru_cache
def packs(u,w):
    u=sorted(u,reverse=True); bins=list(w)
    def go(i):
        if i==len(u): return True
        seen=set()
        for j in range(len(bins)):
            if bins[j]>=u[i] and bins[j] not in seen:
                seen.add(bins[j]); bins[j]-=u[i]
                if go(i+1): bins[j]+=u[i]; return True
                bins[j]+=u[i]
        return False
    return sum(u)<=sum(w) and go(0)
def parts_le(n,maxp):
    if n==0: yield (); return
    for x in range(min(n,maxp),1,-1):
        for r in parts_le(n-x,x): yield (x,)+r
def muN(nu,w):
    nu=tuple(sorted(nu,reverse=True)); w=tuple(sorted(w,reverse=True))
    if not packs(nu,w): return 0
    els=[u for s in range(sum(nu),sum(w)+1) for u in parts_le(s,max(w)) if packs(nu,u) and packs(u,w)]
    els.sort(key=lambda u:(sum(u),-len(u)))
    mu={}
    for i,u in enumerate(els):
        if u==nu: mu[u]=1; continue
        mu[u]=-sum(mu[y] for y in els[:i] if y!=u and packs(y,u))
    return mu[w]
if __name__=='__main__':
    print(muN(eval(sys.argv[1]),eval(sys.argv[2])))
