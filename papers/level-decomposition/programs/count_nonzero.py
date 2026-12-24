"""For P: number of cores below P (M), number of Q with c(P,Q) != 0 and Theta'(Q) < Theta'(P) (level change),
number of same-level Q with c != 0."""
import sys
from core import cores_below, cPQ, canon
from lemma_Estar import theta
def stats(P):
    Qs = cores_below(P); th = theta(P)
    lc = sum(1 for Q in Qs if theta(Q) < th and cPQ(P, Q) != 0)
    sl = sum(1 for Q in Qs if theta(Q) == th and Q != P and cPQ(P, Q) != 0)
    return len(Qs), lc, sl
for a, b in [(4, 4), (6, 4), (6, 6), (8, 4), (8, 6), (10, 4), (12, 4), (8, 8)]:
    print("nu", (a, b), "M, level-change nonzero, same-level nonzero:", stats(((a, b),)))
for P in [((4, 3), (3, 3)), ((5, 3), (4, 2), (3, 2)), ((6, 4), (5, 3)), ((4, 2), (4, 2), (4, 2), (3, 1))]:
    print(P, stats(canon(P)))
