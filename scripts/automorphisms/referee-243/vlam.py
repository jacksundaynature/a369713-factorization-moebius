"""Independent re-computation for the referee report ANS-243 (standard library only).

V_lambda: multiset partitions of the multiset {1^l1, 2^l2, ...}, refinement order.
Elements are sorted tuples of blocks; a block is a tuple of length d (nonnegative ints).
Upper covers = merge two blocks.

Automorphism group order: stabiliser chain; each orbit computed by an exact
search for an isomorphism between individualised colourings (colour refinement
is an isomorphism invariant, leaves are checked edge by edge).
"""
import sys
from itertools import product
from functools import lru_cache


def subvectors(v):
    for p in product(*[range(x + 1) for x in v]):
        if any(p):
            yield p


def vec_partitions(v):
    """all multiset partitions of vector v: lists of blocks in non-increasing (lex) order"""
    v = tuple(v)
    out = []

    def rec(rem, maxp, acc):
        if not any(rem):
            out.append(tuple(acc))
            return
        for p in subvectors(rem):
            if p <= maxp:
                rec(tuple(a - b for a, b in zip(rem, p)), p, acc + [p])

    rec(v, v, [])
    return out


def build(lam):
    """returns elems(list), index(dict), up(list of lists), down, rank"""
    lam = tuple(lam)
    elems = [tuple(sorted(e)) for e in vec_partitions(lam)]
    assert len(set(elems)) == len(elems)
    idx = {e: i for i, e in enumerate(elems)}
    N = sum(lam)
    up = [set() for _ in elems]
    for i, e in enumerate(elems):
        k = len(e)
        for a in range(k):
            for b in range(a + 1, k):
                m = tuple(x + y for x, y in zip(e[a], e[b]))
                rest = list(e[:a] + e[a + 1:b] + e[b + 1:]) + [m]
                up[i].add(idx[tuple(sorted(rest))])
    up = [sorted(s) for s in up]
    down = [[] for _ in elems]
    for i in range(len(elems)):
        for j in up[i]:
            down[j].append(i)
    rank = [N - len(e) for e in elems]
    return elems, idx, up, down, rank


# ---------- exact isomorphism search on DAGs with vertex colours ----------

def refine_pair(G1, c1, G2, c2):
    """joint colour refinement; returns (c1, c2) or None if the colour multisets differ"""
    up1, dn1 = G1
    up2, dn2 = G2
    while True:
        s1 = [(c1[v], tuple(sorted(c1[w] for w in up1[v])), tuple(sorted(c1[w] for w in dn1[v])))
              for v in range(len(c1))]
        s2 = [(c2[v], tuple(sorted(c2[w] for w in up2[v])), tuple(sorted(c2[w] for w in dn2[v])))
              for v in range(len(c2))]
        keys = sorted(set(s1) | set(s2))
        km = {k: i for i, k in enumerate(keys)}
        n1 = [km[s] for s in s1]
        n2 = [km[s] for s in s2]
        if sorted(n1) != sorted(n2):
            return None
        if len(set(n1)) == len(set(c1)):
            return n1, n2
        c1, c2 = n1, n2


def find_iso(G1, c1, G2, c2):
    """search for a colour-preserving isomorphism G1 -> G2 (directed covers). returns map or None"""
    r = refine_pair(G1, c1, G2, c2)
    if r is None:
        return None
    c1, c2 = r
    n = len(c1)
    if len(set(c1)) == n:
        inv2 = {c: v for v, c in enumerate(c2)}
        f = [inv2[c1[v]] for v in range(n)]
        up1, _ = G1
        up2, _ = G2
        for v in range(n):
            if sorted(f[w] for w in up1[v]) != sorted(up2[f[v]]):
                return None
        return f
    # choose smallest nonsingleton cell
    cnt = {}
    for x in c1:
        cnt[x] = cnt.get(x, 0) + 1
    cell = min((k for k in cnt if cnt[k] > 1), key=lambda k: (cnt[k], k))
    v = next(i for i in range(n) if c1[i] == cell)
    newc = max(c1) + 1
    d1 = list(c1)
    d1[v] = newc
    for w in range(n):
        if c2[w] == cell:
            d2 = list(c2)
            d2[w] = newc
            f = find_iso(G1, d1, G2, d2)
            if f is not None:
                return f
    return None


def aut_order(up, down, rank):
    G = (up, down)
    col = list(rank)
    order = 1
    fixed = []
    while True:
        r = refine_pair(G, col, G, col)
        col = r[0]
        n = len(col)
        cnt = {}
        for x in col:
            cnt[x] = cnt.get(x, 0) + 1
        nonsing = [k for k in cnt if cnt[k] > 1]
        if not nonsing:
            return order
        cell = min(nonsing, key=lambda k: (cnt[k], k))
        members = [i for i in range(n) if col[i] == cell]
        v = members[0]
        newc = max(col) + 1
        base = list(col)
        base[v] = newc
        orb = 1
        for w in members[1:]:
            d2 = list(col)
            d2[w] = newc
            if find_iso(G, base, G, d2) is not None:
                orb += 1
        order *= orb
        col = base
        fixed.append(v)


def partitions_int(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions_int(n - p, p):
            yield (p,) + rest


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
