"""check_residual: the finite residue of Theorem 6.4 (Section 6.3 of the paper)
and the multicolour part of condition (C') at masses N >= 7.  Premise of
Proposition 6.5.

  (1) From scratch: all shapes v (vectors up to colour permutation) with
      |v| >= 2 and P(v) = prod(v_i + 1) <= 14 are exactly the 22 listed in the
      paper; for every shape with P(v) <= 60, s(v) <= 6 <=> P(v) <= 14 and
      s(v) <= 4 <=> P(v) <= 10; s(v) agrees with a direct count of splits.
  (2) Residual pairs: all coatoms {alpha, beta} (|alpha|, |beta| >= 2) of all
      shapes lambda = alpha + beta not covered by Theorem 6.4 (alpha != beta
      with s(alpha), s(beta) <= 6, or alpha = beta with s(alpha) <= 4), up to
      colour permutation.  Expected: 778 pairs, 704 with at least two colours,
      74 of these with max D <= 3 (by mass 4:6, 5:15, 6:28, 7:13, 8:7, 9:4,
      10:1), hence 25 with N >= 7.  Maximum mass 26.
  (3) For each of the 25: the rank vector of [0, {alpha, beta}] (by
      enumeration of its elements) differs from the rank vector of V_nu for
      every shape nu of mass N - 1.  Positive control: for every singleton
      coatom of every shape of mass 7..9 the interval rank vector equals that
      of V_{lambda - e_i}.
  (4) Cross-check by brute force (not a premise): for every shape with at
      least two colours of mass 7..MASS4 and every non-singleton coatom
      (no identification by colour permutations), max D >= 4 or the interval
      rank vector differs from all V_nu, |nu| = N - 1.
"""
from itertools import permutations, product
from common import (shapes, coatoms, s_splits, kparts, D_I, rank_vector,
                    interval_rank_vector, sub, unit, emit)

MASS4 = 9
ok = True
out = {}


def P(v):
    r = 1
    for x in v:
        r *= x + 1
    return r


# (1)
small = []
for n in range(2, 40):
    for v in shapes(n):
        if P(v) <= 14:
            small.append(v)
LISTED = [(m,) for m in range(2, 14)] + [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1),
                                         (2, 2), (3, 2), (1, 1, 1), (2, 1, 1)]
good1 = sorted(small) == sorted(LISTED) and len(small) == 22
for n in range(2, 60):
    for v in shapes(n):
        if P(v) > 60:
            continue
        s = s_splits(v)
        good1 &= (s <= 6) == (P(v) <= 14) and (s <= 4) == (P(v) <= 10)
        good1 &= s == len(kparts(v, 2))
ok &= good1
out["(1)_small_shapes"] = {"count": len(small), "matches_list": good1}


# (2)
def canon(L, A, B):
    best = None
    for p in permutations(range(len(L))):
        key = (tuple(L[i] for i in p),
               tuple(sorted((tuple(A[i] for i in p), tuple(B[i] for i in p)))))
        if best is None or key > best:
            best = key
    return best


seen = set()
for al in small:
    for be in small:
        ka, kb = len(al), len(be)
        for m in product(*[list(range(ka)) + [None] for _ in range(kb)]):
            used = [x for x in m if x is not None]
            if len(used) != len(set(used)):
                continue
            d = ka + sum(1 for x in m if x is None)
            A = list(al) + [0] * (d - ka)
            B = [0] * d
            nxt = ka
            for j, x in enumerate(m):
                if x is None:
                    B[nxt] = be[j]
                    nxt += 1
                else:
                    B[x] = be[j]
            A, B = tuple(A), tuple(B)
            if A == B and s_splits(al) > 4:
                continue
            L = tuple(x + y for x, y in zip(A, B))
            seen.add(canon(L, A, B))
multi = [(L, AB) for L, AB in seen if sum(1 for x in L if x) >= 2]
resid = []
for L, (A, B) in multi:
    if max(D_I(A, B).values()) <= 3:
        resid.append((sum(L), L, A, B))
resid.sort()
byN = {}
for r in resid:
    byN[r[0]] = byN.get(r[0], 0) + 1
big = [r for r in resid if r[0] >= 7]
maxN = max(sum(L) for L, _ in seen)
ok &= (len(seen), len(multi), len(resid), len(big), maxN) == (778, 704, 74, 25, 26)
ok &= byN == {4: 6, 5: 15, 6: 28, 7: 13, 8: 7, 9: 4, 10: 1}
out["(2)_residual"] = {"pairs": len(seen), "multicolour": len(multi), "maxD_le_3": len(resid),
                       "by_mass": byN, "mass_ge_7": len(big), "max_mass": maxN}

# (3)
RV = {}
rows = []
good3 = True
for N, L, A, B in big:
    if N - 1 not in RV:
        RV[N - 1] = {rank_vector(nu): nu for nu in shapes(N - 1)}
    rv = interval_rank_vector(A, B)
    hit = RV[N - 1].get(rv)
    good3 &= hit is None
    rows.append("N=%d lambda=%s {%s,%s} maxD=%d match=%s" % (N, L, A, B, max(D_I(A, B).values()), hit))
ctrl = 0
for N in range(7, 10):
    for lam in shapes(N):
        d = len(lam)
        for i in range(d):
            e = unit(d, i)
            mu = tuple(sorted((x for x in sub(lam, e) if x), reverse=True))
            good3 &= interval_rank_vector(e, sub(lam, e)) == rank_vector(mu)
            ctrl += 1
ok &= good3
out["(3)_rank_vectors"] = {"separated": good3, "cases": rows, "positive_controls": ctrl}

# (4)
RV2 = {}
unresolved = []
checked = 0
for N in range(7, MASS4 + 1):
    RV2[N - 1] = set(rank_vector(nu) for nu in shapes(N - 1))
    for lam in shapes(N):
        if len(lam) < 2:
            continue
        for a, b in coatoms(lam):
            if min(sum(a), sum(b)) < 2:
                continue
            checked += 1
            if max(D_I(a, b).values()) >= 4:
                continue
            if interval_rank_vector(a, b) in RV2[N - 1]:
                unresolved.append([list(lam), list(a), list(b)])
ok &= not unresolved
out["(4)_bruteforce_cross_check"] = {"masses": [7, MASS4], "coatoms": checked,
                                     "unresolved": unresolved}
emit("residual", ok, out)
