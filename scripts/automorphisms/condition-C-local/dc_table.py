from lowex import *
from explore1 import partitions
import sys
def unit(i, r, k=1): return tuple(k if j == i else 0 for j in range(r))
def universal_pk(lam, i, k):
    e = lam[i]; R = [x for j, x in enumerate(lam) if j != i]
    return 2 <= k <= e - 1 and (2*k <= e + 1 or R == [1]) or (k == e and False)
bad = []
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for Om in range(lo, hi+1):
    for lam in partitions(Om):
        r = len(lam)
        if max(lam) < 3 or r == 1: continue
        if max(lam) >= 6 and sorted(lam)[-2] <= 2: continue
        om = r
        S = {}
        for i in range(r):
            if lam[i] >= 3 and (i == 0 or lam[i] != lam[i-1]):
                S[(i,1)] = depthcount(lam, unit(i, r))
        N = {}
        for i in range(r):
            if i > 0 and lam[i] == lam[i-1]: continue
            for k in range(2, lam[i] + 1):
                if universal_pk(lam, i, k):
                    N[(i,k)] = depthcount(lam, unit(i, r, k))
        coll = [(s, t) for s in S for t in N if S[s] == N[t]]
        print(Om, lam, 'S', S, 'N', N, 'COLL' if coll else '', coll, flush=True)
