"""Small exact engine for intervals [W,v] in posets of vector partitions.

A vector partition is a sorted tuple of blocks; a block is a tuple of nonnegative
integers (one coordinate per colour).  u <= v means the blocks of u can be grouped
into the blocks of v.  All arithmetic is exact (Python integers).
"""
from functools import lru_cache
import itertools


def vadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def vsub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vle(a, b):
    return all(x <= y for x, y in zip(a, b))


def norm(blocks):
    return tuple(sorted(blocks))


def refines(u, v):
    """True iff u <= v (u finer).  Backtracking assignment of u-blocks to v-slots."""
    if len(u) < len(v):
        return False
    tot_u = [0] * len(u[0])
    for b in u:
        tot_u = vadd(tot_u, b)
    tot_v = [0] * len(v[0])
    for b in v:
        tot_v = vadd(tot_v, b)
    if tuple(tot_u) != tuple(tot_v):
        return False
    ub = sorted(u, key=lambda b: -sum(b))
    rem = [list(b) for b in v]

    def rec(i):
        if i == len(ub):
            return all(not any(r) for r in rem)
        b = ub[i]
        seen = set()
        for j, r in enumerate(rem):
            t = tuple(r)
            if t in seen:
                continue
            seen.add(t)
            if all(x <= y for x, y in zip(b, r)):
                for k in range(len(b)):
                    r[k] -= b[k]
                ok = rec(i + 1)
                for k in range(len(b)):
                    r[k] += b[k]
                if ok:
                    return True
        return False

    return rec(0)


def merges(z):
    """All elements covering z (binary merges)."""
    out = set()
    n = len(z)
    for i in range(n):
        for j in range(i + 1, n):
            if j > i + 1 and z[j] == z[j - 1]:
                continue
            if i > 0 and z[i] == z[i - 1]:
                continue
            rest = list(z[:i]) + list(z[i + 1:j]) + list(z[j + 1:])
            out.add(norm(rest + [vadd(z[i], z[j])]))
    return out


def interval(W, v):
    """Elements of [W,v], listed by increasing rank, with cover lists."""
    W = norm(W)
    v = norm(v)
    if not refines(W, v):
        return None
    levels = [[W]]
    ok = {W: True}
    covers = {}
    while True:
        nxt = set()
        for z in levels[-1]:
            cs = []
            for y in merges(z):
                if y not in ok:
                    ok[y] = refines(y, v)
                if ok[y]:
                    cs.append(y)
                    nxt.add(y)
            covers[z] = cs
        if not nxt:
            break
        levels.append(sorted(nxt))
    return levels, covers


def mobius_from(W, v):
    """Return dict z -> mu(W,z) for all z in [W,v]."""
    res = interval(W, v)
    if res is None:
        return None
    levels, covers = res
    elems = [z for L in levels for z in L]
    idx = {z: i for i, z in enumerate(elems)}
    # below[i] = bitset of elements <= elems[i]
    below = [0] * len(elems)
    down = {z: [] for z in elems}
    for z in elems:
        for y in covers[z]:
            down[y].append(z)
    mu = {}
    for z in elems:
        i = idx[z]
        b = 1 << i
        for y in down[z]:
            b |= below[idx[y]]
        below[i] = b
        if z == elems[0]:
            mu[z] = 1
        else:
            s = 0
            bb = b & ~(1 << i)
            while bb:
                low = bb & -bb
                j = low.bit_length() - 1
                s += mu[elems[j]]
                bb ^= low
            mu[z] = -s
    return mu


def mu(W, v):
    m = mobius_from(W, v)
    return None if m is None else m[norm(v)]


def upper_set(W):
    """All coarsenings of W (U(W)), by rank."""
    W = norm(W)
    levels = [[W]]
    seen = {W}
    while True:
        nxt = set()
        for z in levels[-1]:
            for y in merges(z):
                if y not in seen:
                    seen.add(y)
                    nxt.add(y)
        if not nxt:
            break
        levels.append(sorted(nxt))
    return levels


def mobius_upper(W):
    """mu(W,z) for every z in U(W) (one pass over the whole upper set)."""
    levels = upper_set(W)
    elems = [z for L in levels for z in L]
    idx = {z: i for i, z in enumerate(elems)}
    below = [0] * len(elems)
    mu = {}
    for z in elems:
        i = idx[z]
        b = 1 << i
        # predecessors: elements y with z covering y, inside U(W)
        below[i] = b
    # build down-covers
    down = {z: [] for z in elems}
    for z in elems:
        for y in merges(z):
            down[y].append(z)
    for z in elems:
        i = idx[z]
        b = 1 << i
        for y in down[z]:
            b |= below[idx[y]]
        below[i] = b
        if i == 0:
            mu[z] = 1
        else:
            s = 0
            bb = b & ~(1 << i)
            while bb:
                low = bb & -bb
                j = low.bit_length() - 1
                s += mu[elems[j]]
                bb ^= low
            mu[z] = -s
    return mu


def sign_ok(W, z, m):
    r = len(W) - len(z)
    return (m if r % 2 == 0 else -m) >= 0


def mobius_to(W, v):
    """Return dict z -> mu(z,v) for all z in [W,v]."""
    res = interval(W, v)
    if res is None:
        return None
    levels, covers = res
    elems = [z for L in levels for z in L]
    idx = {z: i for i, z in enumerate(elems)}
    above = [0] * len(elems)
    mu = {}
    for z in reversed(elems):
        i = idx[z]
        b = 1 << i
        for y in covers[z]:
            b |= above[idx[y]]
        above[i] = b
        if z == elems[-1]:
            mu[z] = 1
        else:
            s = 0
            bb = b & ~(1 << i)
            while bb:
                low = bb & -bb
                j = low.bit_length() - 1
                s += mu[elems[j]]
                bb ^= low
            mu[z] = -s
    return mu
