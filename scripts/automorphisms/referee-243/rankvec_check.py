# rank vectors (number of elements by number of blocks) by memoised recursion over blocks in lex order
import sys
from functools import lru_cache
from itertools import product
from vlam import partitions_int, build
sys.setrecursionlimit(10000)
@lru_cache(maxsize=None)
def cnt(rem, maxp):
    # returns tuple poly: coeff[k] = # partitions of rem into k blocks, blocks <= maxp lexicographically, nonincreasing
    if not any(rem): return (1,)
    res=[0]*(sum(rem)+1)
    for p in product(*[range(x+1) for x in rem]):
        if any(p) and p<=maxp:
            sub=cnt(tuple(a-b for a,b in zip(rem,p)),p)
            for k,c in enumerate(sub): res[k+1]+=c
    return tuple(res)
def rv(lam):
    lam=tuple(lam); return cnt(lam,lam)
# cross-check against explicit build for mass<=7
for N in range(1,8):
    for lam in partitions_int(N):
        e,i,up,dn,rk=build(lam)
        from collections import Counter
        c=Counter(len(x) for x in e)
        assert tuple(c[k] for k in range(len(rv(lam))))==rv(lam), lam
print("rv matches explicit construction for mass<=7")
print("sizes:", {str(l):sum(rv(l)) for l in [(2,2,2,2,2),(2,2,1,1,1,1,1,1),(6,),(7,),(8,),(9,),(10,)]})
maxN=int(sys.argv[1])
for N in range(1,maxN+1):
    seen={}
    for lam in partitions_int(N):
        seen.setdefault(rv(lam),[]).append(lam)
    coll=[v for v in seen.values() if len(v)>1]
    print(N, "shapes", sum(len(v) for v in seen.values()), "collisions", coll, flush=True)
