"""Check Lemma 1_j: P = {(m_i,2)}_{i<=j} + thin R, Q core with exactly j blocks of blue 2 (q_i,2):
c(P,Q) = cbig(m,q) * cthin(R, Q'),  cbig = [q packs into m] - [q + (2,0) packs into m]  (1-D, blue ignored),
and cbig(m,q) = sum over non-consecutive lowering sets (tight lemma): cbig = 1 iff q = m lowered by r with
support of r containing no two consecutive integers (values >= 2 may be lowered, q >= 1), else 0."""
import sys
from itertools import combinations_with_replacement
from collections import Counter
from core import packs, canon, cores_below, cPQ
from lemma_split import cthin
def cbig(m, q):
    M = canon([(x, 2) for x in m]); Qb = [(x, 2) for x in q]
    return packs(canon(Qb), M) - packs(canon(Qb + [(2, 0)]), M)
def tight_pred(m, q):
    # q = m lowered: r_v = #lowered at v; recover r from counts top-down: r_v = n_v - n'_v + r_{v+1}
    nm, nq = Counter(m), Counter(q); top = max(m) + 1; r = {top: 0}
    for v in range(top - 1, 0, -1):
        r[v] = nm[v] - nq[v] + r[v + 1]
        if r[v] < 0 or r[v] > nm[v]: return 0
    if r[1] != 0: return 0
    supp = [v for v in r if r[v] > 0]
    return 0 if any(v + 1 in supp for v in supp) else 1
if __name__ == "__main__":
    maxsize, maxnb, jmax = map(int, sys.argv[1:4])
    tot = bad = bad2 = 0; ex = []
    for j in range(1, jmax + 1):
        for ms in combinations_with_replacement(range(1, maxsize), j):
            for nb in range(0, maxnb + 1):
                for R in combinations_with_replacement(range(2, maxsize), nb):
                    if sum(ms) + 2 * j + sum(R) + nb > maxsize: continue
                    Rb = [(l, 1) for l in R]; P = canon([(x, 2) for x in ms] + Rb)
                    for Q in cores_below(P):
                        q = [v[0] for v in Q if v[1] == 2]
                        if len(q) != j: continue
                        rest = canon([v for v in Q if v[1] == 1])
                        cb = cbig(ms, q)
                        tot += 1
                        if cPQ(P, Q) != cb * cthin(Rb, rest): bad += 1; ex.append((ms, R, Q))
                        if cb != tight_pred(list(ms), q): bad2 += 1; ex.append(("tight", ms, q, cb))
    print("pairs", tot, "factorization mismatches", bad, "tight-lemma mismatches", bad2); print(ex[:5])
