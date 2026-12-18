"""Exhaustive check of ANS-273 Theorem 3 / Corollary 4 on a finite range.
usage: python3 enum5.py line B   (values 1..B)
       python3 enum5.py plane B  (nonzero vectors in {0..B}^2)
Enumerates all reduced sum-free (W,y) of rank 3 whose realization classes all have size 2 or 3
(5 blocks: pair+triple; 6 blocks: three pairs), classifies the non-value-injective 5-block ones
by the pattern of Theorem 3, computes Aut / simple-preserving / local counts, checks terminality,
isomorphism classes, local gluings between all isomorphic pairs, and cross-case isomorphisms."""
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, combinations
from core273 import *

T0 = time.time()
mode, B = sys.argv[1], int(sys.argv[2])
if mode == 'line':
    vals = [(i,) for i in range(1, B + 1)]
    c = 1
else:
    vals = [(i, j) for i in range(B + 1) for j in range(B + 1) if i or j]
    c = 2
maxblocks = int(sys.argv[3]) if len(sys.argv) > 3 else 6

intervals = []  # (kind, P)
for n in (5, 6):
    if n > maxblocks:
        continue
    for W in combinations_with_replacement(vals, n):
        tops = defaultdict(list)
        for R in all_multipartitions(W):
            if len(R) == n - 3:
                tops[key(vsum(cl, c) for cl in R)].append(R)
        for y, rs in tops.items():
            # all realizations of y (any shape) -- every partition of W with |y| classes is in tops
            if not all(len(cl) in (2, 3) for R in rs for cl in R):
                continue
            M = groups_M(rs)
            if any(vsum(g, c) in W for g in M):
                continue
            P = Interval(W, y, c, rs)
            assert P.sumfree
            if not P.reduced:
                continue
            vi = P.value_injective()
            intervals.append(((n, vi), P))
print('counts_by_(blocks,value_injective)', sorted(Counter(k for k, _ in intervals).items()))


def ptype(P):
    (R1, R2) = P.reals
    pr1 = [cl for cl in R1 if len(cl) == 2][0]
    pr2 = [cl for cl in R2 if len(cl) == 2][0]
    tr1 = [cl for cl in R1 if len(cl) == 3][0]
    e = msub(tr1, pr2)
    assert len(e) == 1
    e = e[0]
    rep = [p for p in (pr1, pr2) if p[0] == p[1]]
    sq = [p for p in (pr1, pr2) if p[0] != p[1]]
    if not rep:
        return 'A' if e not in pr1 + pr2 else 'B'
    assert len(rep) == 1
    if e == rep[0][0]:
        return 'D'
    if e in sq[0]:
        return 'E'
    return 'C'


expected = {'A': ((0, 1), (1, 6), (2, 7), (3, 1)), 'B': ((0, 1), (1, 5), (2, 6), (3, 1)),
            'C': ((0, 1), (1, 5), (2, 6), (3, 1)), 'D': ((0, 1), (1, 4), (2, 5), (3, 1)),
            'E': ((0, 1), (1, 4), (2, 5), (3, 1))}
exp_aut = {'A': (8, 8, 8), 'B': (2, 2, 2), 'C': (2, 2, 2), 'D': (6, 6, 2), 'E': (4, 2, 2)}
mism = 0
tcount = Counter()
nv = [P for (k, P) in intervals if k == (5, False)]
for P in nv:
    if len(P.reals) != 2:
        print('MISMATCH realizations', P.W, P.y, len(P.reals)); mism += 1; continue
    t = ptype(P)
    tcount[t] += 1
    P.t = t
    auts = isomorphisms(P, P)
    sp = [a for a in auts if psi_of_iso(P, P, a) is not None]
    lo = [a for a in sp if is_local(P, P, psi_of_iso(P, P, a))]
    dl = len(local_gluings_direct(P, P))
    # only coincidence at the top
    D = P.D()
    br = Counter(P.bracket(z) for z in D)
    coinc = [Z for Z, k in br.items() if k > 1]
    term_split = splittings(P)
    sep = [g for g in P.M if len(g) == 3 and len(set(g)) == 1 and all(g in R for R in P.reals)]
    got = (P.rank_sizes(), (len(auts), len(sp), len(lo)), dl, coinc == [P.y], term_split, sep)
    if got[0] != expected[t] or got[1] != exp_aut[t] or dl != len(lo) or coinc != [P.y] or term_split or sep:
        print('MISMATCH', t, P.W, P.y, got); mism += 1
print('non_VI_5block', len(nv), 'types', sorted(tcount.items()))

# isomorphism classes among all intervals, by signature
def sig(P):
    return (P.size(), P.rank_sizes(), tuple(sorted((P.rank[i], len(P.up[i]), len(P.dn[i])) for i in range(P.size()))))

buckets = defaultdict(list)
for k, P in intervals:
    buckets[sig(P)].append((k, P))
classes = []  # list of lists
for s, lst in buckets.items():
    reps = []
    for k, P in lst:
        for cl in reps:
            if isomorphisms(P, cl[0][1], limit=1):
                cl.append((k, P))
                break
        else:
            reps.append([(k, P)])
    classes += reps
print('isomorphism_classes_total', len(classes))
nv_classes = [cl for cl in classes if any(k == (5, False) for k, _ in cl)]
print('classes_containing_nonVI_5block', len(nv_classes))
for cl in nv_classes:
    kinds = Counter(k for k, _ in cl)
    types = Counter(getattr(P, 't', '-') for _, P in cl)
    print('  class size', len(cl), 'kinds', dict(kinds), 'types', dict(types), 'elems', cl[0][1].size())
    if set(kinds) != {(5, False)}:
        print('MISMATCH cross-case isomorphism'); mism += 1
    # local gluing between every isomorphic pair
    pairs = nolocal = 0
    for (k1, P1), (k2, P2) in combinations(cl, 2):
        pairs += 1
        ok = False
        for th in isomorphisms(P1, P2):
            psi = psi_of_iso(P1, P2, th)
            if psi is not None and is_local(P1, P2, psi):
                ok = True
                break
        if not ok:
            nolocal += 1
            print('NO_LOCAL', P1.W, P1.y, P2.W, P2.y)
    print('    pairs', pairs, 'without_local_gluing', nolocal)
    mism += nolocal
print('MISMATCHES', mism)
print('SECONDS', round(time.time() - T0, 3))
