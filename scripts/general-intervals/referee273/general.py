"""Checks of ANS-273 Proposition 5, Theorem 6 and the counts of Sections 4.2 / 4.4.
usage: python3 general.py line B NMAX [nvonly]
All sum-free (W,y) with 2..NMAX blocks (values 1..B, or nonzero vectors of {0..B}^2 for 'plane')
whose realization classes (all classes, including singletons) all have size 2 or 3."""
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from core273 import *

T0 = time.time()
mode, B, NMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
nvonly = len(sys.argv) > 4
if mode == 'line':
    vals, c = [(i,) for i in range(1, B + 1)], 1
else:
    vals, c = [(i, j) for i in range(B + 1) for j in range(B + 1) if i or j], 2

cnt = Counter()
mism = 0
for n in range(2, NMAX + 1):
    for W in combinations_with_replacement(vals, n):
        if time.time() - T0 > 570:
            print('TIMEOUT at n', n, W); print('COUNTS', dict(cnt)); sys.exit(1)
        tops = defaultdict(list)
        for R in all_multipartitions(W):
            tops[key(vsum(cl, c) for cl in R)].append(R)
        for y, rs in tops.items():
            if not all(len(cl) in (2, 3) for R in rs for cl in R):
                continue
            M = groups_M(rs)
            if any(vsum(g, c) in W for g in M):
                continue
            P = Interval(W, y, c, rs)
            vi = P.value_injective()
            cnt['intervals'] += 1
            if not vi:
                cnt['non_value_injective'] += 1
            # ---- Proposition 5 ----
            for g in P.M:
                if len(g) == 3 and len(set(g)) == 1:
                    u = g[0]
                    c1 = all(list(R).count(g) == 1 and all(h == g or h.count(u) <= 1 for h in R) for R in P.reals)
                    if len(P.W) == 3:
                        cnt['u3_trivial_whole'] += 1
                        continue
                    if not c1:
                        continue
                    typeG = [h for h in P.M if contains(g, h)]
                    c2 = all(vsum(h, c) != vsum(k, c) for h in typeG for k in P.M if k not in typeG)
                    if not c2:
                        continue
                    cnt['u3_C1_C2'] += 1
                    b = vsum(g, c)
                    once = list(P.y).count(b) == 1
                    W2, y2 = msub(P.W, g), msub(P.y, (b,))
                    n2 = Interval(W2, y2, c).size()
                    ok = once and P.size() == 3 * n2 and ((b,), g) in splittings(P)
                    if not ok:
                        mism += 1
                        print('PROP5_FAIL', P.W, P.y, g)
            if nvonly and vi:
                continue
            # ---- automorphisms ----
            auts = isomorphisms(P, P)
            cnt['automorphisms'] += len(auts)
            low = [i for i in range(P.size()) if P.rank[i] <= 2]
            atoms = [i for i in range(P.size()) if P.rank[i] == 1]
            # Thm 6.1: determined by ranks 1,2
            if len({tuple(a[i] for i in low) for a in auts}) != len(auts):
                mism += 1; print('THM6_1_FAIL', P.W, P.y)
            sp = []
            for a in auts:
                psi = psi_of_iso(P, P, a)
                if psi is None:
                    continue
                sp.append(a)
                cnt['simple_preserving'] += 1
                loc = is_local(P, P, psi)
                if loc:
                    cnt['local_gluings'] += 1
                if not vi:
                    cnt['nv_simple_preserving'] += 1
                    Rs = {key(cl for cl in R if len(cl) >= 2) for R in P.reals}
                    if {key(psi[h] for h in R) for R in Rs} == Rs:
                        cnt['nv_preserves_realizations'] += 1
                        if not loc:
                            cnt['nv_realization_preserving_not_local'] += 1
                            print('B_NOT_C', P.W, P.y, a)
            # Thm 6.2
            if len({tuple(a[i] for i in atoms) for a in sp}) != len(sp):
                mism += 1; print('THM6_2_FAIL', P.W, P.y)
            # Thm 6.3: kernel
            K = [a for a in auts if all(a[i] == i for i in atoms)]
            lcs = Counter(frozenset(P.dn[i]) for i in range(P.size()) if P.rank[i] == 2)
            t = sum(1 for v in lcs.values() if v == 2)
            if any(v > 2 for v in lcs.values()):
                mism += 1; print('THM6_3_FIBRE>2', P.W, P.y)
            idt = tuple(range(P.size()))
            invol = all(tuple(a[a[i]] for i in range(P.size())) == idt for a in K)
            if not invol or len(K) > 2 ** t or (len(K) & (len(K) - 1)):
                mism += 1; print('THM6_3_FAIL', P.W, P.y, len(K), t)
            cnt['kernel_nontrivial'] += len(K) > 1
            # rank>=3 elements are non-simple
            if any(P.rank[i] >= 3 for i in P.simple):
                mism += 1; print('SIMPLE_RANK3', P.W, P.y)
    print('completed_n', n, dict(cnt), flush=True)
print('COUNTS', dict(cnt))
print('MISMATCHES', mism)
print('SECONDS', round(time.time() - T0, 3))
