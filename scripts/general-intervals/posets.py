"""Intervals [W,y]: levels, covers, realizations, exact isomorphism test.  Standard library only.
A value is a tuple of nonnegative integers; W and y are sequences of values."""
import sys
from collections import defaultdict
from itertools import combinations
sys.setrecursionlimit(20000)

def add(a, b): return tuple(p + q for p, q in zip(a, b))
def total(g):
    s = g[0]
    for t in g[1:]: s = add(s, t)
    return s

def interval(W, y):
    """(levels, covers); elements are sorted tuples of values"""
    y = tuple(sorted(y)); W = tuple(sorted(W))
    def merges(P):
        return {tuple(sorted([P[k] for k in range(len(P)) if k != i and k != j] + [add(P[i], P[j])]))
                for i in range(len(P)) for j in range(i)}
    memo = {}
    def below_y(P):
        if P == y: return True
        if len(P) <= len(y): return False
        if P not in memo: memo[P] = any(below_y(q) for q in merges(P))
        return memo[P]
    assert below_y(W)
    levels = [[W]]; covers = {}
    while levels[-1] != [y]:
        nxt = set()
        for P in levels[-1]:
            covers[P] = {q for q in merges(P) if below_y(q)}; nxt |= covers[P]
        levels.append(sorted(nxt))
    covers[y] = set()
    return levels, covers

def iso(A, B):
    """an isomorphism of the two graded posets (as a dict), or None: colour refinement on both cover graphs
    at once, individualization with backtracking, and a final check of all cover relations"""
    (la, ca), (lb, cb) = A, B
    if [len(l) for l in la] != [len(l) for l in lb]: return None
    V = [(0, p) for l in la for p in l] + [(1, p) for l in lb for p in l]
    up = {(0, p): [(0, q) for q in ca[p]] for p in ca}
    up.update({(1, p): [(1, q) for q in cb[p]] for p in cb})
    dn = defaultdict(list)
    for p in up:
        for q in up[p]: dn[q].append(p)
    def refine(c):
        n = len(set(c.values()))
        while True:
            k = {v: (c[v], tuple(sorted(c[q] for q in up[v])), tuple(sorted(c[q] for q in dn[v]))) for v in V}
            ids = {x: i for i, x in enumerate(sorted(set(k.values())))}; c = {v: ids[k[v]] for v in V}
            if len(ids) == n: return c
            n = len(ids)
    def go(c):
        c = refine(c); cl = defaultdict(lambda: ([], []))
        for v in V: cl[c[v]][v[0]].append(v)
        if any(len(a) != len(b) for a, b in cl.values()): return None
        big = [x for x in cl.values() if len(x[0]) > 1]
        if not big:
            f = {a[0]: b[0] for a, b in cl.values()}
            return f if all({f[q] for q in up[p]} == set(up[f[p]]) for p in f) else None
        a, b = min(big, key=lambda x: len(x[0]))
        for t in b:
            d = dict(c); d[a[0]] = d[t] = -1
            r = go(d)
            if r: return r
        return None
    lev = {(0, p): i for i, l in enumerate(la) for p in l}
    lev.update({(1, p): i for i, l in enumerate(lb) for p in l})
    return go(lev)

def isomorphisms(A, B):
    """all isomorphisms, as dicts element -> element"""
    (la, ca), (lb, cb) = A, B
    if [len(l) for l in la] != [len(l) for l in lb]: return
    def down(cov):
        d = {p: set() for p in cov}
        for p in cov:
            for q in cov[p]: d[q].add(p)
        return d
    da, db = down(ca), down(cb)
    els = [(i, p) for i, l in enumerate(la) for p in l]
    def rec(k, m, used):
        if k == len(els): yield dict(m); return
        i, p = els[k]; need = {m[q] for q in da[p]}
        for r in lb[i]:
            if r not in used and db[r] == need and len(cb[r]) == len(ca[p]):
                m[p] = r; used.add(r)
                yield from rec(k + 1, m, used)
                used.discard(r); del m[p]
    yield from rec(0, {}, set())

def realizations(W, y):
    out = set()
    def rec(rest, ys, acc):
        if not ys:
            if not rest: out.add(tuple(sorted(acc)))
            return
        for r in range(1, len(rest) + 1):
            for c in set(combinations(range(len(rest)), r)):
                g = tuple(rest[i] for i in c)
                if total(g) == ys[0]:
                    rec(tuple(rest[i] for i in range(len(rest)) if i not in c), ys[1:], acc + [g])
    rec(tuple(sorted(W)), tuple(sorted(y)), [])
    return out

def groups(reals):
    """M: submultisets with at least two elements of the classes"""
    return {c for r in reals for g in r for k in range(2, len(g) + 1) for c in combinations(g, k)}

def sum_free(W, y):
    s = set(W)
    return not any(total(g) in s for g in groups(realizations(W, y)))

def families(reals):
    """all families of groups that pack into a realization, as sorted tuples"""
    def packs(E):  # families packing into one class E
        out = {()}; E = tuple(sorted(E))
        def rec(rest, acc):
            out.add(tuple(sorted(acc)))
            if len(rest) < 2: return
            rec(rest[1:], acc)
            for k in range(1, len(rest)):
                for c in combinations(range(1, len(rest)), k):
                    rec(tuple(rest[i] for i in range(1, len(rest)) if i not in c), acc + [(rest[0],) + tuple(rest[i] for i in c)])
        rec(E, []); return out
    res = set()
    for r in reals:
        cur = {()}
        for E in r: cur = {tuple(sorted(a + b)) for a in cur for b in packs(E)}
        res |= cur
    return res

def element(W, fam):
    """[fam]: the multiset obtained from W by merging the groups of fam"""
    rest = list(W)
    for g in fam:
        for t in g: rest.remove(t)
    return tuple(sorted(rest + [total(g) for g in fam]))
