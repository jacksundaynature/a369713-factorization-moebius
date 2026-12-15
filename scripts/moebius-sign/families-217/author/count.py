import sys, itertools
from functools import lru_cache
def count(lam):
    # number of vector partitions of lam (multiset partitions)
    lam=tuple(lam)
    vecs=[v for v in itertools.product(*[range(l+1) for l in lam]) if any(v)]
    # order vecs; count multisets of vecs summing to lam: DP over vecs with arbitrary multiplicity
    idx={}
    from collections import defaultdict
    dp=defaultdict(int); dp[tuple(0 for _ in lam)]=1
    for v in vecs:
        new=defaultdict(int)
        for s,c in dp.items():
            t=list(s)
            while all(t[i]<=lam[i] for i in range(len(lam))):
                new[tuple(t)]+=c
                t=[t[i]+v[i] for i in range(len(lam))]
        dp=new
    return dp[lam]
for lam in eval(sys.argv[1]):
    print(lam, count(lam))
