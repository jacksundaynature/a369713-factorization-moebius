"""check_onecolour: the finite parts of Theorem 5.2 (one colour) and numerical
sanity checks of its inequalities (Section 5 of the paper).

Notation: X(n,a) = number of partitions of n into exactly 4 parts having a
sub-multiset with sum a (= elements of rank n-4 of [0,(a,n-a)] in V_(n));
Y(n) = p_3(n-1) (= elements of rank n-4 of V_(n-1)).

  (1) p_3(m) = floor((m^2+6)/12) against brute force, m <= 600 (Fact 5.1).
  (2) Exact X(n,a) for 6 <= n <= 26, 2 <= a <= n/2: X = Y exactly for the nine
      pairs (6,2),(6,3),(7,2),(7,3),(8,3),(8,4),(9,4),(10,3),(12,5).
      [finite part of Theorem 5.2, used as a premise]
  (3) For (6,2),(6,3),(8,4): the numbers of coatoms of the interval and of
      V_(n-1) are (3,2),(1,2),(2,3).  [premise]
  (4) The six certificates of Table 5.1: at the stated rank, the multiset of
      lower-cover numbers (and, for (7,3), of pairs (lower, upper) with upper
      covers counted inside the interval) differs between the interval and
      V_(n-1); the elements are listed so that the table can be checked by
      hand.  Lower covers are counted on the Hasse diagram and also by the
      formula l(pi) = sum over distinct parts t of floor(t/2).  [premise]
  (5) Numerical sanity checks (not premises; the inequalities are proved):
      L(n,a) > Y(n) and f(n,a) > 0 for 27 <= n <= 300, 2 <= a < n/2;
      U(n) < Y(n) for even 12 <= n <= 300;  by exact enumeration for n <= 80:
      L <= X (a < n/2), X <= U (a = n/2), X != Y for 13 <= n <= 80.
  (6) Direct: the refined rank colouring of V_(n) is discrete, hence
      Aut(V_(n)) = 1, for 6 <= n <= 30; upper bounds 2 and 4 for n = 4, 5.
      [not a premise]
"""
from collections import Counter
from common import build, down_set, aut_upper_bound, emit

ok = True
out = {}


def p3_brute(m):
    return sum(1 for x in range(1, m) for y in range(x, m) if m - x - y >= y)


def p3(m):
    return (m * m + 6) // 12


# (1)
ok &= all(p3_brute(m) == p3(m) for m in range(601))
out["p3_formula_m_le_600"] = ok


def four_parts(n):
    for w in range(1, n + 1):
        for x in range(w, n + 1):
            for y in range(x, n + 1):
                z = n - w - x - y
                if z < y:
                    break
                yield (w, x, y, z)


def subsums(p):
    s = {0}
    for v in p:
        s |= {u + v for u in s}
    return s


def X(n, a, cache={}):
    if n not in cache:
        cache[n] = [subsums(p) for p in four_parts(n)]
    return sum(1 for s in cache[n] if a in s)


# (2)
eq = [(n, a) for n in range(6, 27) for a in range(2, n // 2 + 1) if X(n, a) == p3(n - 1)]
EXPECT = [(6, 2), (6, 3), (7, 2), (7, 3), (8, 3), (8, 4), (9, 4), (10, 3), (12, 5)]
ok &= eq == EXPECT
out["X_eq_Y_pairs_6_le_n_le_26"] = eq

# (3)
def ksub(n, k, a):
    """partitions of n into k parts with a sub-multiset summing to a"""
    res = []

    def rec(r, k, mx, acc):
        if k == 0:
            if r == 0:
                res.append(tuple(acc))
            return
        for x in range(min(r, mx), 0, -1):
            rec(r - x, k - 1, x, acc + [x])
    rec(n, k, n, [])
    return [p for p in res if a in subsums(p)]


co = {}
for n, a in [(6, 2), (6, 3), (8, 4)]:
    co[str((n, a))] = [len(ksub(n, 3, a)), (n - 1) // 2]
ok &= co == {"(6, 2)": [3, 2], "(6, 3)": [1, 2], "(8, 4)": [2, 3]}
out["coatom_counts_interval_vs_target"] = co

# (4)
CERT = {  # (n, a): (rank, kind, interval multiset, target multiset)
    (7, 2): (4, "l", [2, 2, 3], [1, 2, 3]),
    (7, 3): (3, "lu", [(1, 2), (2, 1), (2, 3)], [(1, 1), (2, 2), (2, 3)]),
    (8, 3): (5, "l", [2, 3, 3], [3, 3, 3]),
    (9, 4): (5, "l", [2, 2, 3, 3, 3], [2, 3, 3, 3, 3]),
    (10, 3): (7, "l", [3, 4, 4, 4], [4, 4, 4, 4]),
    (12, 5): (9, "l", [3, 5, 5, 5, 5], [5, 5, 5, 5, 5]),
}


def lformula(pi):
    return sum(t // 2 for t in set(x[0] for x in pi))


certs = {}
for (n, a), (r, kind, eI, eT) in CERT.items():
    el, idx, up, dn, rk = build((n,))
    c = idx[tuple(sorted(((a,), (n - a,))))]
    S = down_set(dn, c)
    el2, idx2, up2, dn2, rk2 = build((n - 1,))
    I_el = sorted(el[x] for x in S if rk[x] == r)
    T_el = sorted(el2[x] for x in range(len(el2)) if rk2[x] == r)
    good = True
    mI, mT = [], []
    for x in S:
        if rk[x] != r:
            continue
        l = len(dn[x])
        good &= l == lformula(el[x])
        u = sum(1 for y in up[x] if y in S)
        mI.append(l if kind == "l" else (l, u))
    for x in range(len(el2)):
        if rk2[x] != r:
            continue
        l = len(dn2[x])
        good &= l == lformula(el2[x])
        mT.append(l if kind == "l" else (l, len(up2[x])))
    mI, mT = sorted(mI), sorted(mT)
    rvI = [sum(1 for x in S if rk[x] == t) for t in range(n - 1)]
    rvT = [rk2.count(t) for t in range(n - 1)]
    good &= mI == sorted(eI) and mT == sorted(eT) and Counter(mI) != Counter(mT)
    good &= rvI == rvT  # these six pairs have equal rank vectors (why a certificate is needed)
    ok &= good
    certs[str((n, a))] = {"rank": r, "kind": kind, "interval": [list(map(list, mI))] if kind == "lu" else mI,
                          "target": [list(map(list, mT))] if kind == "lu" else mT,
                          "interval_elements": ["+".join(str(b[0]) for b in e) for e in I_el],
                          "target_elements": ["+".join(str(b[0]) for b in e) for e in T_el],
                          "equal_rank_vectors": rvI == rvT, "ok": good}
out["certificates"] = certs

# (5)
bad = []
for n in range(27, 301):
    Y = p3(n - 1)
    for a in range(2, (n + 1) // 2):
        if 2 * a == n:
            continue
        L = p3(n - a) + p3(a) + (a // 2) * ((n - a) // 2 - 2)
        if not L > Y:
            bad.append(("L", n, a))
        if not a * (n - a) - 12 * a - n + 2 > 0:
            bad.append(("f", n, a))
for n in range(12, 301, 2):
    k = n // 4
    if not p3(n // 2) + k * (k + 1) // 2 < p3(n - 1):
        bad.append(("U", n))
for n in range(6, 81):
    Y = p3(n - 1)
    for a in range(2, n // 2 + 1):
        x = X(n, a)
        if 2 * a < n:
            L = p3(n - a) + p3(a) + (a // 2) * ((n - a) // 2 - 2)
            if L > x:
                bad.append(("L>X", n, a))
        else:
            k = n // 4
            if x > p3(n // 2) + k * (k + 1) // 2:
                bad.append(("X>U", n, a))
        if n >= 13 and x == Y:
            bad.append(("X=Y", n, a))
ok &= not bad
out["inequality_sanity_failures"] = bad

# (6)
direct = {}
for n in range(4, 31):
    el, idx, up, dn, rk = build((n,))
    ub, lev = aut_upper_bound(up, dn, rk)
    direct[n] = ub
ok &= direct[4] == 2 and direct[5] == 4 and all(direct[n] == 1 for n in range(6, 31))
out["aut_upper_bound_V_(n)_4_to_30"] = direct
emit("onecolour", ok, out)
