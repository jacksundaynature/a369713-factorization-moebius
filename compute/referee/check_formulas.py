#!/usr/bin/env python3
"""Independent referee checks of the other PROVED items of ANS-071 / ANS-073 (from the definitions)."""
import sys
from math import factorial, comb
from collections import Counter
from functools import lru_cache
from itertools import product

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 2000


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def norm(t):
    return tuple(sorted(t, reverse=True))


def upper_mu(elems, merges, top):
    """elems: list; merges(x) -> iterable of covers-ish (one merge). returns mu(x, top), upsets."""
    order = sorted(elems, key=len)
    up = {}
    for x in order:
        s = {x}
        for y in merges(x):
            s |= up[y]
        up[x] = frozenset(s)
    mu = {}
    for x in order:
        mu[x] = 1 if x == top else -sum(mu[y] for y in up[x] if y != x)
    return mu, up


def int_merges(x):
    n = len(x)
    out = set()
    for i in range(n):
        for j in range(i + 1, n):
            out.add(norm(x[:i] + x[i + 1:j] + x[j + 1:] + (x[i] + x[j],)))
    return out


def multinom_word(c):
    r = sum(c.values())
    v = factorial(r)
    for m in c.values():
        v //= factorial(m)
    return r, v


def separating(v, us):
    """True iff v not in { sum eps_i u_i : eps in {-1,0,1} }"""
    sums = {0}
    for u in us:
        sums = {s + e * u for s in sums for e in (-1, 0, 1)}
    return v not in sums


MU = {}
fails = Counter()
counts = Counter()
for k in range(1, KMAX + 1):
    parts = list(partitions(k))
    mu, up = upper_mu(parts, int_merges, (k,))
    MU[k] = mu
    for x in parts:
        l = len(x)
        # ANS-071 (2): exactly one part not divisible by d
        for d in range(2, k + 1):
            nd = [p for p in x if p % d]
            if len(nd) == 1:
                rest = list(x)
                rest.remove(nd[0])
                r, w = multinom_word(Counter(rest))
                counts['071-(2)'] += 1
                if mu[x] != (-1) ** r * w:
                    fails['071-(2)'] += 1
        # ANS-073 (4.2): separating distinguished occurrence
        sep_any = False
        for v in set(x):
            rest = list(x)
            rest.remove(v)
            if separating(v, rest):
                sep_any = True
                r, w = multinom_word(Counter(rest))
                counts['073-(4.2)'] += 1
                if mu[x] != (-1) ** r * w:
                    fails['073-(4.2)'] += 1
                    if fails['073-(4.2)'] <= 3:
                        print('4.2 FAIL', x, v, mu[x])
        # dominant part (basic.md §0) is a special case
        if l >= 2 and x[0] > sum(x[1:]):
            r, w = multinom_word(Counter(x[1:]))
            counts['dominant'] += 1
            if mu[x] != (-1) ** r * w:
                fails['dominant'] += 1
        # ANS-071 (17)
        if l >= 2:
            counts['071-(17)'] += 1
            if abs(mu[x]) > 2 ** (l - 2) * factorial(k - 1) // factorial(k - l):
                fails['071-(17)'] += 1
    # ANS-071 (5): T_d(k) = 2^{floor(k/d)} for d not dividing k
    for d in range(2, k + 1):
        if k % d == 0:
            continue
        T = sum(abs(mu[x]) for x in parts if sum(1 for p in x if p % d) == 1)
        counts['071-(5)'] += 1
        if T != 2 ** (k // d):
            fails['071-(5)'] += 1
    # ANS-071 (18)
    if k >= 2:
        S = sum(abs(v) for v in mu.values())
        counts['071-(18)'] += 1
        p = len(parts)
        if S > p * 2 ** (k - 2) * factorial(k - 1):
            fails['071-(18)'] += 1

# ANS-071 (3): (2^a,4^b,3)
for a in range(0, 9):
    for b in range(0, 5):
        k = 2 * a + 4 * b + 3
        if k > KMAX:
            continue
        x = norm((2,) * a + (4,) * b + (3,))
        counts['071-(3)'] += 1
        if MU[k][x] != (-1) ** (a + b) * comb(a + b, a):
            fails['071-(3)'] += 1


# ANS-071 §7: saturated chains from (1^{d^2}, 2^d) >= L_d
def sat_chains(x, k):
    @lru_cache(maxsize=None)
    def f(y):
        if len(y) == 1:
            return 1
        return sum(f(z) for z in int_merges(y))
    return f(x)


for d in (1, 2, 3):
    k = d * d + 2 * d
    x = norm((1,) * (d * d) + (2,) * d)
    L = factorial(d)
    for j in range(1, d):
        L *= factorial(j) ** 2
    c = sat_chains(x, k)
    counts['071-§7'] += 1
    print(f'§7: d={d}, k={k}: saturated chains {c} >= L_d = {L}: {c >= L}')
    if c < L:
        fails['071-§7'] += 1


# ---------- factorization posets ----------
def factorizations(n, minf=2):
    if n == 1:
        yield ()
        return
    for f in range(minf, n + 1):
        if n % f == 0:
            for rest in factorizations(n // f, f):
                yield (f,) + rest


def fac_merges(x):
    n = len(x)
    out = set()
    for i in range(n):
        for j in range(i + 1, n):
            out.add(tuple(sorted(x[:i] + x[i + 1:j] + x[j + 1:] + (x[i] * x[j],))))
    return out


def factorint(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


@lru_cache(maxsize=None)
def F(n):
    if n == 1:
        return 1
    return sum(F(n // d) for d in range(2, n + 1) if n % d == 0)


def expvec(m, primes):
    return tuple(factorint(m).get(p, 0) for p in primes)


for n in range(2, NMAX + 1):
    fs = list(factorizations(n))
    mu, up = upper_mu(fs, fac_merges, (n,))
    a = sum(abs(v) for v in mu.values())
    fa = factorint(n)
    primes = sorted(fa)
    alpha = [fa[p] for p in primes]
    tau = 1
    for e in alpha:
        tau *= e + 1
    K = tau - 1
    # (12) and exact interval identity
    if K in MU:
        w = [1]
        for e in alpha[:-1]:
            w.append(w[-1] * (e + 1))
        x0 = norm(sum(((wi,) * e for wi, e in zip(w, alpha)), ()))
        # recompute up-set of x0 in P_K
        parts = list(partitions(K))
        muK = MU[K]
        _, upK = upper_mu(parts, int_merges, (K,)) if K <= 16 else (None, None)
        counts['071-(12)'] += 1
        if a > sum(abs(v) for v in muK.values()):
            fails['071-(12)'] += 1
        if upK is not None:
            counts['071-(11) exact'] += 1
            if a != sum(abs(muK[y]) for y in upK[x0]) or len(upK[x0]) != len(fs):
                fails['071-(11) exact'] += 1
    # simple prime factor
    simple = [p for p in primes if fa[p] == 1]
    if simple:
        q = simple[0]
        M = n // q
        counts['071-(7)'] += 1
        if a != (1 if M == 1 else 2 * F(M)):
            fails['071-(7)'] += 1
        counts['071 a<=n^2'] += 1
        if a > n * n:
            fails['071 a<=n^2'] += 1
        # (6) pointwise
        for x in fs:
            marked = [f for f in x if f % q == 0]
            rest = list(x)
            rest.remove(marked[0])
            r, wv = multinom_word(Counter(rest))
            counts['071-(6)'] += 1
            if mu[x] != (-1) ** r * wv:
                fails['071-(6)'] += 1
    # ANS-073 (6.3)/(6.4): coordinate moduli
    if len(primes) >= 2:
        for dv in product(range(1, 4), repeat=len(primes)):
            if all(e % di == 0 for e, di in zip(alpha, dv)):
                continue
            inL = lambda m: all(c % di == 0 for c, di in zip(expvec(m, primes), dv))
            T = 0
            for x in fs:
                out = [f for f in x if not inL(f)]
                if len(out) == 1:
                    rest = list(x)
                    rest.remove(out[0])
                    r, wv = multinom_word(Counter(rest))
                    counts['073-(6.3)'] += 1
                    if mu[x] != (-1) ** r * wv:
                        fails['073-(6.3)'] += 1
                    T += abs(mu[x])
            N = 1
            for p, e, di in zip(primes, alpha, dv):
                N *= p ** (e // di)
            counts['073-(6.4)'] += 1
            if T != (1 if N == 1 else 2 * F(N)):
                fails['073-(6.4)'] += 1
    # ANS-073 (6.2): coatom count = ceil(tau/2) - 1
    coat = sum(1 for x in fs if len(x) == 2)
    counts['073 coatoms'] += 1
    if coat != (tau + 1) // 2 - 1:
        fails['073 coatoms'] += 1
    if n in (6, 36, 12):
        print('a(%d) = %d' % (n, a))

print('KMAX', KMAX, 'NMAX', NMAX)
for key in sorted(counts):
    print(f'{key}: cases {counts[key]}, failures {fails[key]}')
