"""End-to-end check of Theorem D_j's mechanism: w(P) = -sum_{P' level j} Kj^{-1}(P,P') G(P'),
G(P') = sum_{Q <= P', fewer blue-2 blocks} c(P',Q) w(Q), Kj(P,P') = cbig * cthin. Also record max |Kj^{-1}(P,X)| / 4^(Phi(P)-Phi(X))."""
import sys
from functools import lru_cache
from itertools import combinations_with_replacement
from core import cores_below, cPQ, canon, w
from lemma_levelj import cbig
from lemma_split import cthin
def lvl(Q): return sum(1 for v in Q if v[1] == 2)
@lru_cache(maxsize=None)
def Kj(P, Q):
    m = [v[0] for v in P if v[1] == 2]; q = [v[0] for v in Q if v[1] == 2]
    return cbig(m, q) * cthin([v for v in P if v[1] == 1], canon([v for v in Q if v[1] == 1]))
@lru_cache(maxsize=None)
def Kinv(P, Q):  # unitriangular inverse on level-j configs: sum_{P>=X>=Q} K(P,X) Kinv(X,Q) = delta
    if P == Q: return 1
    j = lvl(P)
    return -sum(Kj(P, X) * Kinv(X, Q) for X in cores_below(P) if X != P and lvl(X) == j and Q in set(cores_below(X)))
def Phi(X): return sum(v[0] - 1 for v in X)
def G(P):
    j = lvl(P)
    return sum(cPQ(P, Q) * w(Q) for Q in cores_below(P) if lvl(Q) < j)
maxsize = int(sys.argv[1]); tot = bad = 0; ratio = 0
for j in (1, 2):
    for ms in combinations_with_replacement(range(1, 8), j):
        for nb in range(0, 3):
            for R in combinations_with_replacement(range(2, 7), nb):
                if sum(ms) + 2 * j + sum(R) + nb > maxsize: continue
                P = canon([(x, 2) for x in ms] + [(l, 1) for l in R])
                a = sum(v[0] for v in P)
                lv = [X for X in cores_below(P) if lvl(X) == j]
                pred = -sum(Kinv(P, X) * G(X) for X in lv)
                for X in lv: ratio = max(ratio, abs(Kinv(P, X)) / 4 ** (Phi(P) - Phi(X)))
                tot += 1
                if pred != w(P): bad += 1; print("MISMATCH", P, pred, w(P))
print("P checked", tot, "mismatch", bad, "max |Kj^-1|/4^(Phi(P)-Phi(X))", ratio)
