"""Independent (Python) computation of enriched types and their canonical forms up to renaming colours."""
import itertools, sys, json
from fractions import Fraction
from math import gcd
from functools import lru_cache

@lru_cache(None)
def set_parts(n):
    if n == 0: return [()]
    out = []
    for p in set_parts(n-1):
        out.append(p+((n-1,),))
        for i in range(len(p)): out.append(p[:i]+(p[i]+(n-1,),)+p[i+1:])
    return out

@lru_cache(None)
def class_fams(C):
    """families of disjoint groups (size>=2) inside the class C (sorted tuple of colours)"""
    res = set()
    for r in range(len(C)+1):
        for sub in set(itertools.combinations(C, r)):
            for p in set_parts(r):
                if all(len(b) >= 2 for b in p):
                    res.add(tuple(sorted(tuple(sub[i] for i in b) for b in p)))
    return tuple(res)

_parts = {}
def colour_parts(m, k):
    key = (m, k)
    if key not in _parts:
        W = tuple(c for c in range(len(m)) for _ in range(m[c]))
        s = set()
        def rec(rem, k, cur):
            if len(rem) < 2*k: return
            if k == 0:
                if not rem: s.add(tuple(sorted(cur)))
                return
            a, rest = rem[0], rem[1:]
            for r in range(1, len(rest)-2*(k-1)+1):
                for idx in set(itertools.combinations(range(len(rest)), r)):
                    g = (a,)+tuple(rest[i] for i in idx)
                    ix = set(idx)
                    rec(tuple(rest[i] for i in range(len(rest)) if i not in ix), k-1, cur+[g])
        rec(W, k, []); _parts[key] = tuple(s)
    return _parts[key]

def kernel_vectors(rows, d):
    piv = {}
    for r in rows:
        p = next(i for i, a in enumerate(r) if a); piv[p] = r
    free = [j for j in range(d) if j not in piv]
    val = []
    for j in range(d):
        if j in piv: val.append(tuple(Fraction(-piv[j][f], piv[j][j]) for f in free))
        else: val.append(tuple(Fraction(int(f == j)) for f in free))
    return val

def families(R):
    D = set()
    for H in R:
        for ch in itertools.product(*[class_fams(C) for C in H]):
            D.add(tuple(sorted(g for p in ch for g in p)))
    return D

def type_from_values(m, val, E):
    """val: list of vectors (tuples); returns (m,R,fibres of rank 3..r-1)"""
    dim = len(val[0]); r = sum(len(C)-1 for C in E)
    memo = {}
    def sg(g):
        if g not in memo: memo[g] = tuple(sum(val[c][t] for c in g) for t in range(dim))
        return memo[g]
    y = sorted(sg(C) for C in E)
    R = tuple(sorted(H for H in colour_parts(m, len(E)) if sorted(sg(C) for C in H) == y))
    assert E in R
    D = families(R); vs = set(val); assert len(vs) == len(m)
    fib = {}
    for f in D:
        for g in f: assert sg(g) not in vs
        fib.setdefault((tuple(sorted(c for g in f for c in g)), tuple(sorted(sg(g) for g in f))), []).append(f)
    F = []
    for fs in fib.values():
        if len(fs) > 1:
            rk = sum(len(g)-1 for g in fs[0]); assert rk >= 3
            if rk < r: F.append(tuple(sorted(fs)))
            else: assert sorted(fs) == list(R)
    return (m, R, tuple(sorted(F)))

def canon(t):
    m, R, F = t; d = len(m)
    objs = [('R', H) for H in R]
    def refine(h):
        cells = len(set(h))
        while True:
            def hg(g): return hash(tuple(sorted(h[c] for c in g)))
            add = [[] for _ in range(d)]
            for H in R:
                hs = [hg(g) for g in H]; hh = hash(tuple(sorted(hs)))
                for g, x in zip(H, hs):
                    for c in g: add[c].append((1, hh, x))
            for fb in F:
                fh = [hash(tuple(sorted(hg(g) for g in f))) for f in fb]; bh = hash(tuple(sorted(fh)))
                for f, x in zip(fb, fh):
                    for g in f:
                        for c in g: add[c].append((2, bh, x, hg(g)))
            h = [hash((h[c], tuple(sorted(add[c])))) for c in range(d)]
            n = len(set(h))
            if n == cells: return h
            cells = n
    best = [None]
    def leaf(h):
        o = sorted(range(d), key=lambda c: (-m[c], h[c])); pos = [0]*d
        for i, c in enumerate(o): pos[c] = i
        pg = lambda g: tuple(sorted(pos[c] for c in g))
        pf = lambda f: tuple(sorted(pg(g) for g in f))
        k = (tuple(sorted(m, reverse=True)), tuple(sorted(pf(H) for H in R)), tuple(sorted(tuple(sorted(pf(f) for f in fb)) for fb in F)))
        if best[0] is None or k < best[0]: best[0] = k
    def rec(h):
        h = refine(h); cell = {}
        for c in range(d): cell.setdefault(h[c], []).append(c)
        multi = [(len(v), k) for k, v in cell.items() if len(v) > 1]
        if not multi: return leaf(h)
        for c in cell[min(multi)[1]]:
            g = list(h); g[c] = hash((g[c], 'x1')) if False else hash((g[c], 987654321)); rec(g)
    rec([hash((x, 5)) for x in m])
    return best[0]

def load_states(path, r):
    for ln in open(path):
        a = ln.rstrip('\n').split('|')
        m = tuple(map(int, a[0].split())); d = len(m)
        rows = [list(map(int, s.split())) for s in a[1].split(';') if s.strip()]
        E = tuple(sorted(tuple(c for c in range(d) for _ in range((int(g) >> (4*c)) & 15)) for g in a[2].split()))
        x = list(map(int, a[3].split()))
        assert len(x) == d and min(x) > 0 and all(sum(p*q for p, q in zip(rw, x)) == 0 for rw in rows)
        yield m, rows, E, x, int(a[4])
