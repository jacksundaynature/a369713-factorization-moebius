"""Proposition 4 of ANS-276 on all pairs of separated groups (values 1..VMAX, 3..BMAX blocks):
safe double replacement <=> rho equal <=> sizes equal <=> G2 separated after G1 (and vice versa);
unsafe => strictly larger.  Usage: python3 prop4.py VMAX BMAX"""
import sys
from itertools import combinations_with_replacement, combinations
from collections import Counter
from ref276 import Pair, candidates, c1, c2, c3, replace, multiset_partitions, key

VMAX, BMAX = int(sys.argv[1]), int(sys.argv[2])
cnt = Counter()
bad = []
for n in range(6, BMAX + 1):
    for W in combinations_with_replacement(range(1, VMAX + 1), n):
        ys = {key(sum(p) for p in part) for part in multiset_partitions(W)}
        for y in ys:
            P = Pair(W, y)
            if not (P.reduced and P.sumfree):
                continue
            seps = []
            for g in candidates(P):
                if c1(P, *g) and c2(P, *g):
                    W1, y1 = replace(W, y, [g])
                    if c3(Pair(W1, y1), *g):
                        seps.append(g)
            for g1, g2 in combinations(seps, 2):
                cnt['two_separated'] += 1
                P12 = Pair(*replace(W, y, [g1, g2]))
                std = P12.rho == P.rho
                P1 = Pair(*replace(W, y, [g1]))
                P2 = Pair(*replace(W, y, [g2]))
                s21 = c1(P1, *g2) and c2(P1, *g2) and c3(P12, *g2)
                s12 = c1(P2, *g1) and c2(P2, *g1) and c3(P12, *g1)
                bigger = P12.size() > P.size()
                same = P12.size() == P.size()
                cnt['safe' if std else 'unsafe'] += 1
                if not (std == s21 == s12 == same and (std or bigger)):
                    bad.append((W, y, g1, g2))
    print('done blocks', n, dict(cnt), flush=True)
print('FINAL', dict(cnt), 'failures', len(bad))
