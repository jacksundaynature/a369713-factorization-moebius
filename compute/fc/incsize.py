import sys, functools, math
def tup(l): return tuple(sorted(l,reverse=True))
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
@functools.lru_cache(None)
def N(y,last):
    # merge sequences (distinct resulting states) from y to single part with created sizes > last
    if len(y)==1: return 1
    tot=0; l=list(y); seen=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s=l[i]+l[j]
            if s<=last: continue
            z=tup(l[:i]+l[i+1:j]+l[j+1:]+[s])
            if z in seen: continue
            seen.add(z); tot+=N(z,s)
    return tot
for K in range(10,int(sys.argv[1])+1,2):
    tot=0; mx=0
    for x in parts(K):
        v=N(x,0); tot+=v; mx=max(mx,v)
    print(K,"sum N",tot,"log2/k",round(math.log2(tot)/K,3),"max",mx,flush=True)
