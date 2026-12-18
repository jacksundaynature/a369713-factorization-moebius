"""Theorem 5 self-check: rank-3 reduced sum-free intervals, all classes pairs in every realization,
>=2 realizations. Compare |Aut| with the number of local gluings (self). Usage: python3 thm5check.py VMAX"""
import sys
from collections import Counter
from itertools import combinations_with_replacement
from core import realizations, groups_M, is_sumfree, is_reduced, interval, automorphisms
from gluing import data, local_gluings
from c3check import coarsenings


def main(VMAX):
    st = Counter()
    bad = []
    for W in combinations_with_replacement(range(1, VMAX + 1), 6):
        for y in coarsenings(W, 3):
            if len(y) != 3:
                continue
            reals = realizations(W, y, 0)
            if len(reals) < 2:
                continue
            if any(len(cl) != 2 for R in reals for cl in R):
                continue
            M = groups_M(reals)
            if not is_sumfree(W, M, 0) or not is_reduced(W, y, reals, 0):
                continue
            st['intervals'] += 1
            elems, up = interval(W, y, 0)
            na = len(automorphisms(elems, up))
            d = data(W, y, 0)
            ng = len(local_gluings(d, d, 0, 0))
            st['realizations=%d' % len(reals)] += 1
            if na == ng:
                st['aut_eq_gluings'] += 1
            else:
                bad.append((W, y, na, ng))
    for k in sorted(st):
        print(f"{k}: {st[k]}")
    print("mismatches:", len(bad), bad[:10])


if __name__ == "__main__":
    main(int(sys.argv[1]))
