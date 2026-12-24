"""Provides cthin. Main program: checks a formula (working notes, not used in paper.md) for P = {(m,2)} + thin R against core.cPQ.
Lemma 1: Q with a tag-2 block (q,2): c = [q in {m, m-1}] * c_thin(R, Q minus (q,2)).
Lemma 2/3: Q all tag-1: c = c0 - c2, c0 = sum_{S sub {(2,0),(1,1)}} (-1)^|S| [exists x: Q+S packs into R+{(x,1),(m-x,1)}],
c2 = sum_S (-1)^|S| [Q+S packs into R+{(m,0)}]."""
import sys
from itertools import combinations_with_replacement
from core import packs, canon, cores_below, cPQ
A2 = [(), ((2, 0),), ((1, 1),), ((2, 0), (1, 1))]
def cthin(R, Q):
    return sum((-1) ** len(S) * packs(canon(list(Q) + list(S)), canon(list(R))) for S in A2 + [((0, 2),), ((2, 0), (0, 2)), ((1, 1), (0, 2)), ((2, 0), (1, 1), (0, 2))])
def c_split(m, R, Q):
    c0 = 0
    for S in A2:
        QS = canon(list(Q) + list(S))
        if any(packs(QS, canon(list(R) + [(x, 1), (m - x, 1)])) for x in range(0, m // 2 + 1)): c0 += (-1) ** len(S)
    c2 = sum((-1) ** len(S) * packs(canon(list(Q) + list(S)), canon(list(R) + [(m, 0)])) for S in A2)
    return c0 - c2, c0, c2
if __name__ == "__main__":
    maxsize, maxnb = int(sys.argv[1]), int(sys.argv[2])
    tot = bad = 0; ex = []
    for m in range(1, maxsize):
        for nb in range(0, maxnb + 1):
            for R in combinations_with_replacement(range(2, maxsize), nb):
                if m + 2 + sum(R) + nb > maxsize: continue
                Rb = [(l, 1) for l in R]; P = canon([(m, 2)] + Rb)
                for Q in cores_below(P):
                    if Q == P: continue
                    true = cPQ(P, Q)
                    t2 = [v for v in Q if v[1] == 2]
                    if t2:
                        q = t2[0][0]; rest = list(Q); rest.remove(t2[0])
                        pred = cthin(Rb, canon(rest)) if q in (m, m - 1) else 0
                    else:
                        pred = c_split(m, Rb, Q)[0]
                    tot += 1
                    if pred != true: bad += 1; ex.append((m, R, Q, true, pred))
    print("pairs (P,Q)", tot, "mismatch", bad); print(ex[:5])
