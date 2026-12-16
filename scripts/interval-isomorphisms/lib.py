"""REQ-259: lower intervals [0,x] via the 'nonunit block' model.
x = multiset of blocks (monomials = tuples of exponents). Element z <= x  <->  multiset of
nonunit monomials packable into x. Order: z <= z' iff there is a map nonunit(z)->nonunit(z')
with fibre sums <= target (pack). Standard library only."""
from itertools import product
from collections import Counter, defaultdict
import sys
sys.setrecursionlimit(10000)

def deg(m): return sum(m)
def le(a, b): return all(p <= q for p, q in zip(a, b))
def sub(a, b): return tuple(p - q for p, q in zip(a, b))
def add(a, b): return tuple(p + q for p, q in zip(a, b))

def pack(z, T):
    """can multiset z (list of nonunit monomials) be packed into targets T (list)?"""
    z = sorted(z, key=lambda m: (-deg(m), m))
    cap = list(T)
    def rec(i):
        if i == len(z): return True
        D = z[i]; tried = set()
        for j, c in enumerate(cap):
            if c in tried: continue
            tried.add(c)
            if le(D, c):
                cap[j] = sub(c, D)
                if rec(i + 1): cap[j] = c; return True
                cap[j] = c
        return False
    return rec(0)

_partcache = {}
def nonunit_parts(B):
    """set of sorted tuples of nonunit monomials over all partitions of monomial B"""
    if B in _partcache: return _partcache[B]
    out = set()
    def rec(rem, cur, last):
        # choose next nonunit part D <= rem, D >= last in order (to avoid dupes), or stop
        out.add(tuple(sorted(cur)))
        for D in product(*[range(r + 1) for r in rem]):
            if deg(D) >= 2 and (last is None or D >= last):
                rec(sub(rem, D), cur + [D], D)
    rec(B, [], None)
    _partcache[B] = out
    return out

def down(x):
    """elements of [0,x] as sorted tuples of nonunit monomials"""
    blocks = [b for b in x if deg(b) >= 2]
    S = {()}
    for b in blocks:
        S = {tuple(sorted(s + p)) for s in S for p in nonunit_parts(b)}
    return S

class Pos:
    def __init__(self, elems, leq):
        self.elems = list(elems); n = len(self.elems); self.n = n
        idx = {e: i for i, e in enumerate(self.elems)}
        L = [[leq(a, b) for b in self.elems] for a in self.elems]
        self.L = L
        self.up = [[] for _ in range(n)]
        for i in range(n):
            ups = [j for j in range(n) if j != i and L[i][j]]
            for j in ups:
                if not any(k != j and L[k][j] for k in ups):
                    self.up[i].append(j)
        self.dn = [[] for _ in range(n)]
        for i in range(n):
            for j in self.up[i]: self.dn[j].append(i)
        self.rank = [len(e) - sum(deg(m) for m in e) for e in self.elems]  # rank up to constant

def lower_pos(x):
    D = down(x)
    return Pos(sorted(D), lambda a, b: pack(list(a), list(b)))

def monos(x):
    return sorted({m for e in down(x) for m in e})

class FastPos:
    """Hasse diagram of [0,x] in the nonunit model via single merges (no pairwise pack)."""
    def __init__(self, x):
        x = [tuple(b) for b in x]
        d = len(x[0]); tot = tuple(sum(b[i] for b in x) for i in range(d))
        S = down(x); self.elems = sorted(S); self.n = len(self.elems)
        idx = {e: i for i, e in enumerate(self.elems)}
        self.up = [[] for _ in range(self.n)]
        for i, z in enumerate(self.elems):
            units = list(tot)
            for m in z:
                for c in range(d): units[c] -= m[c]
            cand = set()
            zl = list(z)
            for a in range(len(zl)):
                for b in range(a + 1, len(zl)):
                    rest = zl[:a] + zl[a + 1:b] + zl[b + 1:]
                    cand.add(tuple(sorted(rest + [add(zl[a], zl[b])])))
                for c in range(d):
                    if units[c] > 0:
                        e = tuple(1 if t == c else 0 for t in range(d))
                        cand.add(tuple(sorted(zl[:a] + zl[a + 1:] + [add(zl[a], e)])))
            for c in range(d):
                for c2 in range(c, d):
                    if units[c] > (1 if c == c2 else 0) - 1 and units[c2] > 0 and (c != c2 or units[c] >= 2):
                        e = tuple((t == c) + (t == c2) for t in range(d))
                        cand.add(tuple(sorted(zl + [e])))
            self.up[i] = sorted({idx[w] for w in cand if w in idx})
        self.dn = [[] for _ in range(self.n)]
        for i in range(self.n):
            for j in self.up[i]: self.dn[j].append(i)
        self.rank = [sum(deg(m) - 1 for m in e) for e in self.elems]

def fast_with_order(x):
    """FastPos plus the full order matrix L (transitive closure of the Hasse diagram)."""
    p = FastPos(x); n = p.n
    order = sorted(range(n), key=lambda i: -p.rank[i])
    upset = [0] * n
    for i in order:
        m = 1 << i
        for j in p.up[i]: m |= upset[j]
        upset[i] = m
    p.L = [[bool(upset[i] >> j & 1) for j in range(n)] for i in range(n)]
    return p
