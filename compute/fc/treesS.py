import sys, functools, math, collections
def tup(l): return tuple(sorted(l,reverse=True))
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
K=int(sys.argv[1])
bySet=collections.Counter()
@functools.lru_cache(None)
def walk(y,last):
    # returns Counter of frozenset(created sizes) -> number of chains
    if len(y)==1: return {frozenset():1}
    out=collections.Counter(); l=list(y); seen=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s=l[i]+l[j]
            if s<=last: continue
            z=tup(l[:i]+l[i+1:j]+l[j+1:]+[s])
            if z in seen: continue
            seen.add(z)
            for S,c in walk(z,s).items(): out[S|{s}]+=c
    return dict(out)
for x in parts(K):
    for S,c in walk(x,0).items(): bySet[S]+=c
mx=max(bySet.values())
worst=max(bySet.items(), key=lambda t:t[1])
ratio=max(c**(1/len(S)) if S else 1 for S,c in bySet.items())
print(K,"#sets",len(bySet),"max chains per set",mx,"at",sorted(worst[0]),"max c^(1/|S|)",round(ratio,3),"total",sum(bySet.values()))
