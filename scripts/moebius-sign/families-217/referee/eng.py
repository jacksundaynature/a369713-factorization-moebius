"""Independent small engine for the referee report ANS-219 (does not import REQ-217 code).

Vector partitions are sorted tuples of nonzero integer vectors (tuples).
"""
import itertools
from collections import Counter


def canon(blocks):
    return tuple(sorted(tuple(b) for b in blocks))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def leqv(a, b):
    return all(x <= y for x, y in zip(a, b))


def refines(z, v):
    """Can the blocks of z be grouped into the blocks of v?"""
    z = sorted(z, key=lambda b: -sum(b))
    cap = [list(b) for b in v]
    n = len(z)

    def rec(i):
        if i == n:
            return all(not any(c) for c in cap)
        b = z[i]
        seen = set()
        for j, c in enumerate(cap):
            key = tuple(c)
            if key in seen:
                continue
            if all(x <= y for x, y in zip(b, c)):
                seen.add(key)
                for k in range(len(b)):
                    c[k] -= b[k]
                if rec(i + 1):
                    for k in range(len(b)):
                        c[k] += b[k]
                    return True
                for k in range(len(b)):
                    c[k] += b[k]
        return False

    if len(z) < len(v):
        return False
    return rec(0)


def grouping(z, v):
    """Return a list g with g[i] = index of the block of v receiving block i of z (z as given)."""
    order = sorted(range(len(z)), key=lambda i: -sum(z[i]))
    cap = [list(b) for b in v]
    g = [None] * len(z)

    def rec(t):
        if t == len(order):
            return all(not any(c) for c in cap)
        i = order[t]
        b = z[i]
        for j, c in enumerate(cap):
            if all(x <= y for x, y in zip(b, c)):
                for k in range(len(b)):
                    c[k] -= b[k]
                g[i] = j
                if rec(t + 1):
                    return True
                for k in range(len(b)):
                    c[k] += b[k]
        return False

    assert rec(0)
    return g


def merges(z):
    out = set()
    n = len(z)
    for i in range(n):
        for j in range(i + 1, n):
            if j > i + 1 and z[j] == z[j - 1] and False:
                pass
            r = list(z[:i]) + list(z[i + 1:j]) + list(z[j + 1:]) + [add(z[i], z[j])]
            out.add(canon(r))
    return out


def interval(W, v):
    """All elements of [W, v] and their upward covers inside the interval."""
    W = canon(W)
    v = canon(v)
    elems = {W: None}
    frontier = [W]
    covers = {}
    cache = {}
    while frontier:
        nxt = []
        for z in frontier:
            cs = []
            for y in merges(z):
                if y not in cache:
                    cache[y] = refines(y, v)
                if cache[y]:
                    cs.append(y)
                    if y not in elems:
                        elems[y] = None
                        nxt.append(y)
            covers[z] = cs
        frontier = nxt
    return list(elems), covers


def mobius_to_top(elems, covers, top):
    """mu(z, top) for all z in a poset given by upward covers (all elements <= top)."""
    idx = {z: i for i, z in enumerate(elems)}
    order = sorted(elems, key=len)  # fewer blocks = higher
    up = {}
    mu = {}
    for z in order:
        u = 0
        for y in covers[z]:
            u |= (1 << idx[y]) | up[y]
        up[z] = u
        if z == top:
            mu[z] = 1
        else:
            s = 0
            uu = u
            while uu:
                low = uu & -uu
                k = low.bit_length() - 1
                s += mu[elems[k]]
                uu ^= low
            mu[z] = -s
    return mu


def mu_interval(W, v):
    elems, covers = interval(W, v)
    mu = mobius_to_top(elems, covers, canon(v))
    return mu[canon(W)], elems, covers, mu


def down_set(v):
    """All refinements of v (as canonical tuples), with upward covers inside the down-set."""
    v = canon(v)
    elems = {v}
    frontier = [v]
    while frontier:
        nxt = []
        for z in frontier:
            for i, b in enumerate(z):
                if i and z[i] == z[i - 1]:
                    continue
                rest = list(z[:i]) + list(z[i + 1:])
                for a in itertools.product(*[range(x + 1) for x in b]):
                    if not any(a) or a == b:
                        continue
                    c = sub(b, a)
                    if a > c:
                        continue
                    y = canon(rest + [a, c])
                    if y not in elems:
                        elems.add(y)
                        nxt.append(y)
        frontier = nxt
    elems = list(elems)
    S = set(elems)
    covers = {z: [y for y in merges(z) if y in S] for z in elems}
    return elems, covers


def all_partitions(lam):
    """All vector partitions of content lam."""
    lam = tuple(lam)
    vecs = [t for t in itertools.product(*[range(k + 1) for k in lam]) if any(t)]
    out = []

    def rec(rem, start, cur):
        if not any(rem):
            out.append(tuple(cur))
            return
        for i in range(start, len(vecs)):
            b = vecs[i]
            if leqv(b, rem):
                cur.append(b)
                rec(sub(rem, b), i, cur)
                cur.pop()

    rec(lam, 0, [])
    return [canon(p) for p in out]
