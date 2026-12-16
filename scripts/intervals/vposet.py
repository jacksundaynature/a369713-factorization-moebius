"""REQ-257: V_lambda (multiset partitions under refinement), intervals, poset isomorphism.
Standard library only."""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
import sys

sys.setrecursionlimit(10000)


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def vadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def merges(x):
    """all distinct upper covers of multiset-of-vectors x (sorted tuple)"""
    out = set()
    n = len(x)
    for i in range(n):
        for j in range(i + 1, n):
            if j > i + 1 and x[j] == x[j - 1]:
                continue
            if i > 0 and x[i] == x[i - 1]:
                continue
            rest = x[:i] + x[i + 1:j] + x[j + 1:]
            out.add(tuple(sorted(rest + (vadd(x[i], x[j]),))))
    return out


def build_up(bottom):
    """coarsening poset U(bottom): returns elements list, up-cover dict"""
    bottom = tuple(sorted(bottom))
    up = {}
    stack = [bottom]
    while stack:
        x = stack.pop()
        if x in up:
            continue
        up[x] = merges(x)
        stack.extend(c for c in up[x] if c not in up)
    return up


def bottom_of(lam):
    s = len(lam)
    units = []
    for i, m in enumerate(lam):
        e = tuple(1 if k == i else 0 for k in range(s))
        units += [e] * m
    return tuple(sorted(units))


def down_covers(up):
    dn = defaultdict(set)
    for x, cs in up.items():
        for c in cs:
            dn[c].add(x)
    return dn


def lower_interval(x, dn):
    seen = {x}
    st = [x]
    while st:
        y = st.pop()
        for c in dn.get(y, ()):
            if c not in seen:
                seen.add(c)
                st.append(c)
    return seen


def upper_set(x, up):
    seen = {x}
    st = [x]
    while st:
        y = st.pop()
        for c in up[y]:
            if c not in seen:
                seen.add(c)
                st.append(c)
    return seen


# ---------- poset as graph ----------
class Poset:
    """nodes 0..n-1, up[i] = list of upper covers, rank[i]"""

    def __init__(self, elems, upmap):
        elems = list(elems)
        idx = {e: i for i, e in enumerate(elems)}
        self.n = len(elems)
        self.elems = elems
        self.up = [[idx[c] for c in upmap[e] if c in idx] for e in elems]
        self.dn = [[] for _ in elems]
        for i, cs in enumerate(self.up):
            for j in cs:
                self.dn[j].append(i)
        mx = max(len(e) for e in elems)
        self.rank = [mx - len(e) for e in elems]  # rank from bottom


def refine(nodes_up, nodes_dn, colors):
    """1-dim WL on directed Hasse diagram; colors list of hashables -> stable int colors"""
    n = len(colors)
    # initial relabel
    m = {c: i for i, c in enumerate(sorted(set(colors)))}
    col = [m[c] for c in colors]
    k = len(m)
    while True:
        sig = [(col[i], tuple(sorted(col[j] for j in nodes_up[i])), tuple(sorted(col[j] for j in nodes_dn[i]))) for i in range(n)]
        m = {}
        # canonical relabel: sort signatures so ids are comparable across runs on unions
        for s in sorted(set(sig)):
            m[s] = len(m)
        new = [m[s] for s in sig]
        if len(m) == k:
            return new
        col, k = new, len(m)


def wl_hash(P):
    c = refine(P.up, P.dn, P.rank)
    # canonical: rerun relabel stable via sorted signature: the ids depend only on structure
    return (P.n, tuple(sorted(Counter(c).items())))


def isomorphic(P, Q):
    if P.n != Q.n:
        return False
    n = P.n
    up = P.up + [[j + n for j in l] for l in Q.up]
    dn = P.dn + [[j + n for j in l] for l in Q.dn]
    base = [(r,) for r in P.rank] + [(r,) for r in Q.rank]

    def check(col):
        # col discrete per side
        a = {}
        for i in range(n):
            a.setdefault(col[i], []).append(i)
        f = [None] * n
        for i in range(n, 2 * n):
            l = a.get(col[i])
            if l is None or len(l) != 1:
                return False
            f[l[0]] = i - n
        for i in range(n):
            if sorted(f[j] for j in P.up[i]) != sorted(Q.up[f[i]]):
                return False
        return True

    def rec(colors, depth):
        col = refine(up, dn, colors)
        cl = defaultdict(lambda: [[], []])
        for i, c in enumerate(col):
            cl[c][0 if i < n else 1].append(i)
        for c, (a, b) in cl.items():
            if len(a) != len(b):
                return False
        nontriv = [(len(a), c) for c, (a, b) in cl.items() if len(a) > 1]
        if not nontriv:
            return check(col)
        _, c = min(nontriv)
        a, b = cl[c]
        v = a[0]
        for w in b:
            newc = [(x,) for x in col]
            newc[v] = (-1 - depth,)
            newc[w] = (-1 - depth,)
            if rec(newc, depth + 1):
                return True
        return False

    return rec(base, 0)


def is_product_decomposable_small(P):
    """not used for large posets"""
    raise NotImplementedError
