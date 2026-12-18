"""Independent referee program for ANS-280 (REF280).
Builds, from the definitions of paper6 Section 1, for a pair (W,y) of
multisets of positive integers:
  realizations, M, D (families packing into a realization), packing order on D,
  the interval [W,y] computed directly by merging (not via Lemma 1.1),
  the evaluation map pi: D -> [W,y],
and tests isomorphism of intervals and of diagrams Q exactly
(colour refinement + individualisation backtracking, final map verified).
Standard library only.
"""
from collections import Counter
from itertools import combinations
import sys

def msub(c, g):  # Counter c minus tuple g, or None
    d = Counter(c)
    for v in g:
        if d[v] <= 0:
            return None
        d[v] -= 1
        if d[v] == 0:
            del d[v]
    return d

def submultisets(cnt, minsize=0):
    """all sub-multisets (sorted tuples) of Counter cnt"""
    vals = sorted(cnt)
    out = []
    def rec(i, cur):
        if i == len(vals):
            if len(cur) >= minsize:
                out.append(tuple(cur))
            return
        v = vals[i]
        for k in range(cnt[v] + 1):
            rec(i + 1, cur + [v] * k)
    rec(0, [])
    return out

def realizations(W, y):
    """all partitions of multiset W into classes with sums = multiset y.
    returns set of realizations, each a sorted tuple of sorted class tuples (all classes)."""
    res = set()
    def rec(rem, ys, acc):
        if not rem:
            if not ys:
                res.add(tuple(sorted(acc)))
            return
        if not ys:
            return
        m = min(rem)
        rest = msub(rem, (m,))
        for t in sorted(set(ys)):
            ys2 = list(ys); ys2.remove(t)
            for s in submultisets(rest):
                if m + sum(s) == t:
                    cls = tuple(sorted((m,) + s))
                    rec(msub(rem, cls), ys2, acc + [cls])
    rec(Counter(W), sorted(y), [])
    return res

def class_families(c):
    """families (sorted tuples of groups) packing into a single class c (tuple)."""
    res = set()
    def rec(rem, acc, last):
        res.add(tuple(sorted(acc)))
        for g in submultisets(rem, 2):
            if acc and g < last:
                continue
            rec(msub(rem, g), acc + [g], g)
    rec(Counter(c), [], None)
    return res

def packs(f, g):
    """does family f pack into family g (multiset of groups)?"""
    caps = [Counter(x) for x in g]
    fs = sorted(f, key=lambda x: -len(x))
    def rec(i):
        if i == len(fs):
            return True
        m = fs[i]
        seen = set()
        for j, cap in enumerate(caps):
            key = (g[j], tuple(sorted(cap.items())))
            if key in seen:
                continue
            seen.add(key)
            d = msub(cap, m)
            if d is None:
                continue
            caps[j] = d
            ok = rec(i + 1)
            caps[j] = cap
            if ok:
                return True
        return False
    return rec(0)

def content(f):
    c = Counter()
    for g in f:
        c.update(g)
    return c

def evalf(W, f):
    c = Counter(W)
    c.subtract(content(f))
    out = []
    for v, k in c.items():
        assert k >= 0
        out += [v] * k
    out += [sum(g) for g in f]
    return tuple(sorted(out))

def rank_f(f):
    return sum(len(g) - 1 for g in f)

def can_coarsen(Z, y):
    """can y be obtained from Z by merging (partition of Z with class sums y)?"""
    if sum(Z) != sum(y) or len(Z) < len(y):
        return False
    xs = sorted(Z, reverse=True); caps = sorted(y, reverse=True)
    def rec(i):
        if i == len(xs):
            return all(c == 0 for c in caps)
        x = xs[i]; seen = set()
        for j in range(len(caps)):
            c = caps[j]
            if c < x or c in seen:
                continue
            seen.add(c)
            caps[j] = c - x
            if rec(i + 1):
                caps[j] = c; return True
            caps[j] = c
        return False
    return rec(0)

def can_coarsen_slow(Z, y):
    return len(realizations(Z, y)) > 0

class Pair:
    def __init__(self, W, y):
        self.W = tuple(sorted(W)); self.y = tuple(sorted(y))
        self.reals_full = sorted(realizations(self.W, self.y))
        self.reals = [tuple(c for c in R if len(c) >= 2) for R in self.reals_full]
        self.M = set()
        for R in self.reals:
            for c in R:
                for g in submultisets(Counter(c), 2):
                    self.M.add(g)
    def sumfree(self):
        Ws = set(self.W)
        return all(sum(g) not in Ws for g in self.M)
    def reduced(self):
        # every entry of y is the sum of a class with >=2 elements in some realization
        good = set()
        for R in self.reals:
            for c in R:
                good.add(sum(c))
        return all(v in good for v in self.y)
    def build(self, order=True):
        # D
        self.branch = []
        D = set()
        for R in self.reals:
            fam = {()}
            for c in R:
                cf = class_families(c)
                fam = {tuple(sorted(a + b)) for a in fam for b in cf}
            self.branch.append(fam)
            D |= fam
        self.D = sorted(D, key=lambda f: (rank_f(f), f))
        # interval by merging from W
        y = self.y
        memo = {}
        def ok(Z):
            if Z not in memo:
                memo[Z] = can_coarsen(Z, y)
            return memo[Z]
        start = self.W
        I = {start}; frontier = [start]; edges = set()
        while frontier:
            nf = []
            for Z in frontier:
                L = list(Z)
                done = set()
                for i in range(len(L)):
                    for j in range(i + 1, len(L)):
                        key = (L[i], L[j])
                        if key in done:
                            continue
                        done.add(key)
                        Z2 = L[:i] + L[i + 1:j] + L[j + 1:] + [L[i] + L[j]]
                        Z2 = tuple(sorted(Z2))
                        if not ok(Z2):
                            continue
                        edges.add((Z, Z2))
                        if Z2 not in I:
                            I.add(Z2); nf.append(Z2)
            frontier = nf
        self.I = sorted(I, key=lambda Z: (-len(Z), Z))
        Ii = {Z: i for i, Z in enumerate(self.I)}
        self.Icov = sorted((Ii[a], Ii[b]) for a, b in edges)
        self.pi = []
        for f in self.D:
            Z = evalf(self.W, f)
            assert Z in Ii, (self.W, self.y, f, Z)
            self.pi.append(Ii[Z])
        assert set(self.pi) == set(range(len(self.I))), "pi not surjective"
        if order:
            self.build_order()
        return self
    def build_order(self):
        Di = {f: i for i, f in enumerate(self.D)}
        n = len(self.D)
        rk = [rank_f(f) for f in self.D]
        cont = [content(f) for f in self.D]
        below = [0] * n  # bitset of strict lower elements
        for j in range(n):
            for i in range(n):
                if rk[i] < rk[j] or (rk[i] == rk[j] and i == j):
                    if i == j:
                        continue
                    if any(cont[i][v] > cont[j][v] for v in cont[i]):
                        continue
                    if packs(self.D[i], self.D[j]):
                        below[j] |= 1 << i
        self.Dbelow = below
        self.Dcov = []
        for j in range(n):
            U = 0
            b = below[j]; x = b
            while x:
                i = (x & -x).bit_length() - 1; x &= x - 1
                U |= below[i]
            cv = b & ~U
            x = cv
            while x:
                i = (x & -x).bit_length() - 1; x &= x - 1
                self.Dcov.append((i, j))

    def ranknums(self):
        c = Counter(len(self.W) - len(Z) for Z in self.I)
        return tuple(c[k] for k in range(max(c) + 1))
    def interval_graph(self):
        n = len(self.I)
        return Graph(n, [0] * n, self.Icov)
    def diagram_graph(self):
        nD = len(self.D); nI = len(self.I)
        cols = [0] * nD + [1] * nI
        edges = list(self.Dcov) + [(a + nD, b + nD) for a, b in self.Icov] + [(i, nD + self.pi[i]) for i in range(nD)]
        return Graph(nD + nI, cols, edges)
    def fibers(self):
        c = Counter(self.pi)
        return c

class Graph:
    def __init__(self, n, cols, edges):
        self.n = n; self.cols = list(cols)
        self.out = [[] for _ in range(n)]; self.inn = [[] for _ in range(n)]
        self.E = set(edges)
        for a, b in edges:
            self.out[a].append(b); self.inn[b].append(a)

def refine_step(G, col):
    return [hash((col[v], tuple(sorted(col[u] for u in G.out[v])), tuple(sorted(col[u] for u in G.inn[v])))) for v in range(G.n)]

def refine(G, col):
    k = len(set(col))
    while True:
        c2 = refine_step(G, col)
        k2 = len(set(c2))
        col = c2
        if k2 == k:
            return col
        k = k2

def invariant(G):
    return (G.n, len(G.E), tuple(sorted(Counter(refine(G, G.cols)).items())))

def joint_refine(G1, c1, G2, c2):
    k = None
    while True:
        c1 = refine_step(G1, c1); c2 = refine_step(G2, c2)
        if sorted(c1) != sorted(c2):
            return None, None
        k2 = len(set(c1))
        if k2 == k:
            return c1, c2
        k = k2

def iso(G1, G2):
    """exact isomorphism preserving vertex colours and directed edges; returns map or None"""
    if G1.n != G2.n or len(G1.E) != len(G2.E):
        return None
    c1, c2 = joint_refine(G1, list(G1.cols), G2, list(G2.cols))
    if c1 is None:
        return None
    return _search(G1, G2, c1, c2, 0)

def _search(G1, G2, c1, c2, depth):
    cnt = Counter(c1)
    if all(v == 1 for v in cnt.values()):
        pos = {c: i for i, c in enumerate(c2)}
        m = [pos[c] for c in c1]
        for a, b in G1.E:
            if (m[a], m[b]) not in G2.E:
                return None
        return m
    # choose smallest non-singleton class
    target = min((k for k, v in cnt.items() if v > 1), key=lambda k: (cnt[k], k))
    v = next(i for i in range(G1.n) if c1[i] == target)
    newc = hash(('ind', depth, target))
    for w in range(G2.n):
        if c2[w] != target:
            continue
        d1 = list(c1); d2 = list(c2)
        d1[v] = newc; d2[w] = newc
        e1, e2 = joint_refine(G1, d1, G2, d2)
        if e1 is None:
            continue
        r = _search(G1, G2, e1, e2, depth + 1)
        if r is not None:
            return r
    return None

# ---------------- branch / elementary analysis ----------------

def groups_below(R):
    s = set()
    for c in R:
        s |= set(submultisets(Counter(c), 2))
    return s

def isolated(P):
    gs = [groups_below(R) for R in P.reals]
    for i in range(len(gs)):
        for j in range(i + 1, len(gs)):
            if gs[i] & gs[j]:
                return False
    fib = Counter(P.pi)
    top = max(range(len(P.I)), key=lambda k: -len(P.I[k]))
    top = [k for k in range(len(P.I)) if len(P.I[k]) == len(P.y)][0]
    for k, m in fib.items():
        if m > 1 and k != top:
            return False
    return True

def elementary_sig(R):
    """None if not elementary, else sorted tuple lambda(R)"""
    types = Counter(R)
    lam = []
    for c, h in types.items():
        if len(c) == 2:
            lam.append(h + 1)
        elif len(c) == 3 and h == 1:
            a, b, cc = c
            if a == b == cc:
                lam.append(3)
            elif a == b or b == cc:
                lam += [2, 2]
            else:
                return None
        else:
            return None
    tl = list(types)
    for i in range(len(tl)):
        for j in range(i + 1, len(tl)):
            if groups_below([tl[i]]) & groups_below([tl[j]]):
                return None
    return tuple(sorted(lam))
