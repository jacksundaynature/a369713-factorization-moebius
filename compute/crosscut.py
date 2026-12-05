# Inclusion-exclusion over merge atoms: S(M) = sum_{y in union of up-sets of M within [nu,w]} mu(y,w), computed only from
# the order (using sum_{y>=m} mu(y,w) = [m==w]); compare with the direct sum.
import sys
from itertools import combinations
from functools import lru_cache
from muN import packs, parts_le, muN
def sym(t): return tuple(sorted(t,reverse=True))
k=int(sys.argv[1]); w=(k,)
@lru_cache(None)
def allel(): return [y for t in range(2,k+1) for y in parts_le(t,t)]
def minimal(S):
    S=list(set(S)); return tuple(sorted(y for y in S if not any(z!=y and packs(z,y) for z in S)))
@lru_cache(None)
def S(M):
    tot=0
    for r in range(1,len(M)+1):
        for T in combinations(M,r):
            if r==1: val=1 if T[0]==w else 0
            else:
                ub=[y for y in allel() if all(packs(m,y) for m in T)]
                val=S(minimal(ub)) if ub else 0
            tot+=(-1)**(r+1)*val
    return tot
for nu in [(3,2,2),(3,2,2,2),(3,3,2,2),(4,2,2),(4,3,2,2)]:
    merges=minimal({sym(nu[:i]+nu[i+1:j]+nu[j+1:]+(nu[i]+nu[j],)) for i in range(len(nu)) for j in range(i+1,len(nu))})
    direct=sum(muN(y,w) for y in allel() if packs(nu,y) and any(packs(A,y) for A in merges))
    print(nu,'direct',direct,'crosscut',S(merges))
