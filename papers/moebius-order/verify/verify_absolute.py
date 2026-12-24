#!/usr/bin/env python3
"""Checks for the appendix "Two colours: an absolute-value recurrence, and the mass of the inverse coefficients".
Exact integers, standard library only.  python3 verify_absolute.py [KFULL KCOEF]   (default 8 14)

Part 1 builds V_(k,k) from its definition (merging blocks), computes omega = mu(0,.) by the defining recurrence, and
compares with (B.6), (B.7), (B.15).  Part 2 computes upper Moebius values from sets of coarsenings.  Part 3 checks
Theorem B.6, part 4 the ingredients of Theorem B.4.  Every part has controls that must fail."""
import sys
from math import comb, exp, factorial
from itertools import combinations
from collections import Counter
from functools import lru_cache

KF, KC = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (8, 14)
FAILED = []
ATOMS = ((2, 0), (1, 1), (0, 2))
SUBSETS = [s for r in range(4) for s in combinations(ATOMS, r)]


def ok(name, value):
    if not value:
        FAILED.append(name)
    return "ok" if value else "FAILED"


def merges(p):
    return {tuple(sorted([p[x] for x in range(len(p)) if x != i and x != j] + [(p[i][0] + p[j][0], p[i][1] + p[j][1])]))
            for i, j in combinations(range(len(p)), 2)}


def multisets(a, b, blocks):
    out = []

    def rec(i, x, y, cur):
        if x == 0 == y:
            out.append(tuple(sorted(cur)))
            return
        for k in range(i, len(blocks)):
            u, v = blocks[k]
            if u <= x and v <= y:
                rec(k, x - u, y - v, cur + [blocks[k]])
    rec(0, a, b, [])
    return out


def full(a, b):
    return multisets(a, b, [(i, j) for i in range(a + 1) for j in range(b + 1) if i + j >= 1])


def mixed(a, b):
    return multisets(a, b, [(i, j) for i in range(1, a + 1) for j in range(1, b + 1) if i + j >= 3])


class Upper:
    """sets of coarsenings, and mu(u, top)"""

    def __init__(self):
        self.up_, self.mu_ = {}, {}

    def up(self, p):
        if p not in self.up_:
            r = {p}
            for q in merges(p):
                r |= self.up(q)
            self.up_[p] = r
        return self.up_[p]

    def mu(self, p):
        if p not in self.mu_:
            self.mu_[p] = 1 if len(p) == 1 else -sum(self.mu(q) for q in self.up(p) if q != p)
        return self.mu_[p]


def box(k):
    V = sorted(full(k, k), key=lambda p: -len(p))
    down = {p: {p} for p in V}
    for p in V:
        for q in merges(p):
            down[q] |= down[p]
    om = {}
    for p in V:
        om[p] = 1 if len(p) == 2 * k else -sum(om[q] for q in down[p] if q != p)
    return V, down, om


def part1(k):
    V, down, om = box(k)
    big = lambda p: tuple(v for v in p if sum(v) > 1)
    states = [big(p) for p in V if all(min(v) >= 1 and sum(v) >= 3 for v in big(p))]
    states.sort(key=lambda P: sum(map(sum, P)) - len(P))
    tot = lambda P: (sum(v[0] for v in P), sum(v[1] for v in P))

    def pad(Q):
        a, b = k - tot(Q)[0], k - tot(Q)[1]
        return None if a < 0 or b < 0 else tuple(sorted(tuple(Q) + ((1, 0),) * a + ((0, 1),) * b))

    def leq(Q, P):
        q = pad(Q)
        return q is not None and q in down[pad(P)]
    w = {P: om[pad(P)] for P in states}
    c, cbad, below = {}, {}, {P: [Q for Q in states if Q != P and leq(Q, P)] for P in states}
    for P in states:
        for Q in below[P]:
            fit = [leq(Q + S, P) for S in SUBSETS]
            c[P, Q] = sum((-1) ** len(S) * f for S, f in zip(SUBSETS, fit))
            cbad[P, Q] = c[P, Q] + fit[-1]                         # control: S = A omitted

    def recurrence(coeff):
        x = {}
        for P in states:
            x[P] = 1 if P == () else -sum(coeff[P, Q] * x[Q] for Q in below[P])
        return sum(x[P] != w[P] for P in states)
    K = {}
    for P in states:
        K[P] = 1 if P == () else sum(abs(c[P, Q]) * K[Q] for Q in below[P])
    t, T = (k, k), ((k, k),)
    C = [P for P in states if tot(P) == t]
    g = {P: -sum(c[P, Q] * w[Q] for Q in below[P] if tot(Q) != t) for P in C}
    Kt = {}
    for P in C:
        Kt[P] = abs(g[P]) + sum(Kt[Q] for Q in below[P] if tot(Q) == t)
    U = Upper()
    mu = {P: U.mu(P) for P in C}
    one = (k - 1) + sum(abs(w[P]) for P in C if P != T)
    A = sum(abs(mu[P] * g[P]) for P in C)
    checks = [ok("B.6 k=%d" % k, recurrence(c) == 0),
              ok("B.7 k=%d" % k, sum(w[P] for P in C) == 1 - k),
              ok("B.11 k=%d" % k, all(c[P, Q] == 1 for P in C for Q in below[P] if tot(Q) == t)),
              ok("B.15a k=%d" % k, all(g[P] == w[P] + sum(w[Q] for Q in below[P] if tot(Q) == t) for P in C)),
              ok("B.15b k=%d" % k, sum(mu[P] * g[P] for P in C) == w[T])]
    print("k=%d nu=%d K=%d K_t=%d one_step=%d A=%d L=%d states=%d | (B.6) (B.7) (B.11) (B.15): %s" % (
        k, w[T], K[T], Kt[T], one, A, sum(map(abs, mu.values())), len(C), " ".join(checks)), flush=True)
    if k == 5:
        c1 = dict(c)
        P, Q = ((1, 2), (2, 1)), ()
        c1[P, Q] = -c1[P, Q]
        n1, n2 = recurrence(c1), recurrence(cbad)
        print("   controls: one coefficient changed in sign: %d wrong values; S=A omitted: %d wrong values; %s" % (
            n1, n2, ok("controls part 1", n1 > 0 and n2 > 0)))


def part2():
    U = Upper()
    c0 = 3 * (1.2020569031595942 / 4) ** (1 / 3)
    for k in range(2, KC + 1):
        C = mixed(k, k)
        n = 2 * k
        mu = {P: U.mu(P) for P in C}
        b20 = all(len(P) == 1 or abs(mu[P]) <= min(factorial(len(P)) * factorial(len(P) - 1) // 2,
                                                   2 ** (len(P) - 2) * (2 * n) ** (4 * (len(P) - 1) / 3)) for P in C)
        zeros = all(len(set(P)) == 1 and len(P) >= 3 for P in C if mu[P] == 0)
        print("k=%d states=%d L=%d | (B.19) (B.20), zeros only at >=3 equal blocks: %s %s %s" % (
            k, len(C), sum(map(abs, mu.values())), ok("B.19", len(C) <= exp(c0 * n ** (2 / 3))), ok("B.20", b20),
            ok("zeros", zeros)), flush=True)
    U = Upper()
    z = all(len(set(P)) == 1 and len(P) >= 3 for a in range(1, 11) for b in range(1, 11) if a + b >= 3
            for P in mixed(a, b) if U.mu(P) == 0)
    print("zeros in the 10 x 10 rectangle:", ok("zeros rectangle", z))


def part3():
    W, U = Upper(), Upper()
    img = lambda f, p: tuple(sorted(map(f, p)))
    F = lambda v: (2 * v[0] + v[1], v[0] + 2 * v[1])
    G = lambda v: (2 * v[0] + 2 * v[1],) * 2
    L = lambda a, b: sum(abs(U.mu(P)) for P in mixed(a, b)) if a and b else 0
    for a, b in [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (1, 1), (2, 1), (3, 1), (2, 2), (4, 1), (3, 2), (5, 1), (4, 2), (3, 3)]:
        V = full(a, b)
        iso = all({img(F, q) for q in W.up(p)} == U.up(img(F, p)) and len(W.up(p)) == len(U.up(img(F, p)))
                  and W.mu(p) == U.mu(img(F, p)) for p in V)
        l, m, r = L(a, b), sum(abs(W.mu(p)) for p in V), L(2 * a + b, a + 2 * b)
        bot = tuple(sorted([(1, 0)] * a + [(0, 1)] * b))
        coeff = U.mu(tuple(sorted([(2, 1)] * a + [(1, 2)] * b)))
        print("(a,b)=(%d,%d): L=%d M=%d L(2a+b,a+2b)=%d nu=%d | (B.17), isomorphism, last assertion: %s %s %s" % (
            a, b, l, m, r, W.mu(bot), ok("B.17", l <= m <= r), ok("iso", iso), ok("coefficient", coeff == W.mu(bot))))
    V = full(2, 2)
    n = sum(W.mu(p) != U.mu(img(G, p)) for p in V)
    print("control, G in place of F on V_(2,2): %d of %d values differ; %s" % (n, len(V), ok("control part 3", n > 0)))
    S = []
    for m in range(1, 7):
        s = sum(abs(W.mu(p)) for p in full(m, 0))
        S.append((s, L(2 * m, m)))
    print("(B.18), pairs S(m), L(2m,m), m=1..6:", S, ok("B.18", all(x <= y for x, y in S)))


def part4():
    x, y = (2, 1), (1, 2)

    @lru_cache(None)
    def fits(Q, caps):
        if not Q:
            return True
        a, b = Q[0]
        return any(p >= a and q >= b and fits(Q[1:], tuple(sorted(caps[:i] + ((p - a, q - b),) + caps[i + 1:])))
                   for i, (p, q) in enumerate(caps) if i == 0 or caps[i] != caps[i - 1])

    def c(P, Q):
        return sum((-1) ** len(T) * fits(tuple(sorted(Q + T, key=lambda v: -sum(v))), tuple(sorted(P))) for T in SUBSETS)
    want = {(0, 0): 1, (1, 0): -1, (0, 1): -1, (1, 1): 1}
    good, w = True, {}
    for r in range(7):
        for s in range(7):
            P = (x,) * r + (y,) * s
            d = {(i, j): c(P, (x,) * i + (y,) * j) for i in range(r + 1) for j in range(s + 1)}
            good &= all(v == want.get((r - i, s - j), 0) for (i, j), v in d.items())
            w[r, s] = 1 if r == s == 0 else -sum(d[q] * w[q] for q in d if q != (r, s))
    print("Step 1, r,s<=6: coefficients, values 1:", ok("step 1 c", good), ok("step 1 omega", set(w.values()) == {1}))

    def S(N):
        lay = {(1,) * N: 1}
        for _ in range(N - 1):
            new = Counter()
            for p, m in lay.items():
                for q in {tuple(sorted([p[h] for h in range(len(p)) if h != i and h != j] + [p[i] + p[j]]))
                          for i, j in combinations(range(len(p)), 2)}:
                    new[q] += m
            lay = new
        return lay[(N,)]
    A, vals = 1, []
    for q in range(1, 5):
        A = factorial(q)
        for j in range(1, q):
            A *= factorial(j) ** 2
        vals.append((q * (q + 1), A, S(q * (q + 1))))
    print("Step 3, triples N, A_q, S_N:", vals, ok("step 3", all(a <= s for _, a, s in vals)))


for k in range(2, KF + 1):
    part1(k)
part2()
part3()
part4()
print("ALL OK" if not FAILED else "FAILED: %s" % FAILED)
sys.exit(1 if FAILED else 0)
