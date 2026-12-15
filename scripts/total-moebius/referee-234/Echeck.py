#!/usr/bin/env python3
"""E(lambda) three ways:
 (A) solve prod_{v} (1-x^v)^{-E(v)} = 1 + sum x_i coefficient by coefficient (no closed formula used);
 (B) the closed formula of ANS-233 T3;
 (C) definition: E = chi~(Delta(Pi_n-bar)/S_lambda) = (1/|G|) sum_g mu(Pi_n^g) (Burnside; chains fixed
     setwise are fixed pointwise), computed by brute force for n <= NMAX_C.
"""
import sys, itertools, json
from fractions import Fraction
from math import factorial, gcd
from functools import reduce, lru_cache


def mobius(n):
    res, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    if m > 1:
        res = -res
    return res


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


# ---------- (A) ----------
Ecache = {}


def norm(v):
    return tuple(sorted((x for x in v if x), reverse=True))


def binom_gen(e, k):
    # [t^k](1-t)^{-e} = e(e+1)...(e+k-1)/k!
    r = Fraction(1)
    for j in range(k):
        r = r * (e + j) / (j + 1)
    return r


def E_A(lam):
    lam = norm(lam)
    if lam in Ecache:
        return Ecache[lam]
    if sum(lam) == 1:
        Ecache[lam] = 1
        return 1
    d = len(lam)
    box = list(itertools.product(*[range(x + 1) for x in lam]))
    # series as dict over box
    S = {tuple([0] * d): Fraction(1)}
    for v in box:
        if not any(v) or v == lam:
            continue
        e = E_A(v)
        if e == 0:
            continue
        # multiply S by (1-x^v)^{-e} truncated to box
        newS = {}
        for mono, c in S.items():
            k = 0
            while True:
                m2 = tuple(a + k * b for a, b in zip(mono, v))
                if any(a > l for a, l in zip(m2, lam)):
                    break
                newS[m2] = newS.get(m2, 0) + c * binom_gen(e, k)
                k += 1
        S = newS
    coef = S.get(lam, 0)
    target = 0  # sum(lam) >= 2: coefficient of x^lam in 1+sum x_i is 0
    E = target - coef
    assert E.denominator == 1
    Ecache[lam] = int(E)
    return int(E)


# ---------- (B) ----------
def E_B(lam):
    n = sum(lam)
    g = reduce(gcd, lam)
    s = Fraction(0)
    for d in range(1, g + 1):
        if g % d:
            continue
        t = Fraction(factorial(n // d))
        for l in lam:
            t /= factorial(l // d)
        s += mobius(d) * (-1) ** ((d - 1) * n // d) * t
    r = (-1) ** (n - 1) * s / n
    assert r.denominator == 1
    return int(r)


# ---------- (C) ----------
def set_partitions(n):
    # restricted growth strings
    res = []
    def rec(i, a, m):
        if i == n:
            res.append(tuple(a))
            return
        for b in range(m + 1):
            a.append(b)
            rec(i + 1, a, max(m, b + 1) if b == m else m)
            a.pop()
    rec(0, [], 0)
    return res


def canon(blocks):
    return frozenset(frozenset(b) for b in blocks)


def all_partitions_sets(n):
    out = []
    for rgs in set_partitions(n):
        bl = {}
        for i, b in enumerate(rgs):
            bl.setdefault(b, []).append(i)
        out.append(canon(bl.values()))
    return out


def refines(p, q):
    # p <= q : every block of p inside a block of q
    lookup = {}
    for j, b in enumerate(q):
        for x in b:
            lookup[x] = j
    return all(len({lookup[x] for x in b}) == 1 for b in p)


def mu_fixed(parts, g):
    fixed = [p for p in parts if canon([[g[x] for x in b] for b in p]) == p]
    fixed.sort(key=lambda p: -len(p))
    mu = {}
    for i, s in enumerate(fixed):
        if i == 0:
            mu[s] = 1  # finest partition (always fixed)
            continue
        mu[s] = -sum(mu[p] for p in fixed[:i] if len(p) > len(s) and refines(p, s))
    return mu[fixed[-1]]


def E_C(lam):
    n = sum(lam)
    parts = all_partitions_sets(n)
    # colours: positions
    groups = []
    pos = 0
    for l in lam:
        groups.append(list(range(pos, pos + l)))
        pos += l
    tot = 0
    cnt = 0
    for perms in itertools.product(*[itertools.permutations(gp) for gp in groups]):
        g = {}
        for gp, pm in zip(groups, perms):
            for a, b in zip(gp, pm):
                g[a] = b
        if all(g[x] == x for x in g):
            tot += (-1) ** (n - 1) * factorial(n - 1)
        else:
            tot += mu_fixed(parts, g)
        cnt += 1
    r = Fraction(tot, cnt)
    assert r.denominator == 1, (lam, r)
    return int(r)


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    NC = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    out = {}
    for n in range(2, NMAX + 1):
        for lam in partitions(n):
            a, b = E_A(lam), E_B(lam)
            c = E_C(lam) if n <= NC else None
            ok = (a == b) and (c is None or c == a)
            out[",".join(map(str, lam))] = a
            if not ok or n <= 6:
                print(n, lam, a, b, c, "OK" if ok else "MISMATCH", flush=True)
            if not ok:
                print("MISMATCH", lam, a, b, c)
    json.dump(out, open("E_values.json", "w"))
    print("done; shapes:", len(out))
