"""Lemma E*: Theta'(X) = sum over blocks with blue>=2 of (2*blue-1). If Q <= P core and Theta'(Q) = Theta'(P), then
c(P,Q) = prod_{y>=2} cbig_y * cthin(R, Q'), cbig_y = [q_y packs into m_y] - [q_y + (2,0) packs into m_y].
Also check Theta' strictly decreases otherwise (Theta'(Q) < Theta'(P))."""
import sys
from itertools import combinations_with_replacement
from core import packs, canon, cores_below, cPQ
from lemma_split import cthin
def theta(X): return sum(2 * v[1] - 1 for v in X if v[1] >= 2)
def cbig_class(Pc, Qc):
    return packs(canon(Qc), canon(Pc)) - packs(canon(Qc + [(2, 0)]), canon(Pc))
if __name__ == "__main__":
    maxsize, ymax = int(sys.argv[1]), int(sys.argv[2])
    blocks = [(x, y) for x in range(1, maxsize) for y in range(1, ymax + 1) if x + y >= 3 and not (y == 1 and x < 2)]
    tot = bad = badmono = 0; ex = []
    for n in range(1, int(sys.argv[3]) if len(sys.argv) > 3 else 5):
        for P in combinations_with_replacement(blocks, n):
            if sum(map(sum, P)) > maxsize or all(v[1] <= 1 for v in P): continue
            P = canon(P); th = theta(P)
            for Q in cores_below(P):
                tq = theta(Q)
                if tq > th: badmono += 1
                if tq != th: continue
                pred = cthin([v for v in P if v[1] == 1], canon([v for v in Q if v[1] == 1]))
                for y in range(2, ymax + 1):
                    pred *= cbig_class([v for v in P if v[1] == y], [v for v in Q if v[1] == y])
                tot += 1
                if pred != cPQ(P, Q): bad += 1; ex.append((P, Q, cPQ(P, Q), pred))
    print("same-level pairs", tot, "mismatch", bad, "monotonicity violations", badmono); print(ex[:4])
