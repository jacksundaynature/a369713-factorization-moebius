#!/usr/bin/env python3
"""Independent sanity checks for ANS-158 (referee REQ-170).

Elements of V_{a,b}: multisets of nonzero blocks (red, blue) summing to (a,b),
stored as sorted tuples.  x <= y iff y is obtained from x by merging blocks.
S = support subposet: no pure block of size >= 3, each of (2,0),(1,1),(0,2) at most once.
Homology: reduced Betti numbers of the order complex over GF(p).
"""
import sys, itertools
from functools import lru_cache

def norm(blocks):
    return tuple(sorted(blocks))

def splits(x):
    out = set()
    for idx, (r, b) in enumerate(x):
        if idx > 0 and x[idx - 1] == (r, b):
            continue
        rest = x[:idx] + x[idx + 1:]
        for r1 in range(r + 1):
            for b1 in range(b + 1):
                if (r1, b1) == (0, 0) or (r1, b1) == (r, b):
                    continue
                r2, b2 = r - r1, b - b1
                if (r1, b1) > (r2, b2):
                    continue
                out.add(norm(rest + ((r1, b1), (r2, b2))))
    return out

def in_S(x):
    for (r, b) in x:
        if (b == 0 and r >= 3) or (r == 0 and b >= 3):
            return False
    for q in ((2, 0), (1, 1), (0, 2)):
        if x.count(q) > 1:
            return False
    return True

class Interval:
    """Closed lower set [0, t] in V, with order as bitsets."""
    def __init__(self, t):
        t = norm(t)
        self.t = t
        elems = {t}
        frontier = [t]
        while frontier:
            nf = []
            for x in frontier:
                for s in splits(x):
                    if s not in elems:
                        elems.add(s); nf.append(s)
            frontier = nf
        self.elems = sorted(elems, key=lambda x: (len(x), x))  # fewer blocks = higher
        self.idx = {x: i for i, x in enumerate(self.elems)}
        n = len(self.elems)
        down = [0] * n
        for x in self.elems:  # increasing #blocks = decreasing rank
            pass
        for x in sorted(self.elems, key=lambda x: -len(x)):  # bottom first
            i = self.idx[x]
            d = 1 << i
            for s in splits(x):
                d |= down[self.idx[s]]
            down[i] = d
        self.down = down
        self.bottom = max(self.elems, key=len)

    def le(self, x, y):
        return (self.down[self.idx[y]] >> self.idx[x]) & 1 == 1

    def open_below(self, y, S=False):
        """elements strictly between bottom and y"""
        d = self.down[self.idx[y]]
        out = []
        for x in self.elems:
            i = self.idx[x]
            if (d >> i) & 1 and x != y and x != self.bottom:
                if not S or in_S(x):
                    out.append(x)
        return out

def rel(I, P):
    """strict order relation restricted to P: dict x -> set of y > x in P"""
    Ps = set(P)
    up = {x: set() for x in P}
    for x in P:
        for y in P:
            if x != y and I.le(x, y):
                up[x].add(y)
    return up

def core(P, up):
    """remove beat points (upper or lower) until none; returns remaining list"""
    P = set(P)
    down = {x: set() for x in P}
    for x in P:
        for y in up[x]:
            down[y].add(x)
    up = {x: set(up[x]) for x in P}
    changed = True
    while changed:
        changed = False
        for x in list(P):
            U = up[x]
            # upper beat: U has a minimum m: m in U and U subset of up[m] | {m}
            bp = False
            for m in U:
                if U - {m} <= up[m]:
                    bp = True; break
            if not bp:
                D = down[x]
                for m in D:
                    if D - {m} <= down[m]:
                        bp = True; break
            if bp:
                P.discard(x)
                for y in up[x]: down[y].discard(x)
                for y in down[x]: up[y].discard(x)
                del up[x]; del down[x]
                changed = True
    return P, up

def chains(P, up):
    P = sorted(P, key=lambda x: -len(x))  # bottom-ish first (more blocks first)
    simplices = []
    def ext(ch):
        simplices.append(ch)
        last = ch[-1]
        for y in up[last]:
            ext(ch + (y,))
    for x in P:
        ext((x,))
    return simplices

def betti(P, up, p):
    sims = chains(P, up)
    bydim = {}
    for s in sims:
        bydim.setdefault(len(s) - 1, []).append(s)
    maxd = max(bydim) if bydim else -1
    index = {d: {s: i for i, s in enumerate(bydim.get(d, []))} for d in range(-1, maxd + 1)}
    index[-1] = {(): 0}
    ranks = {}
    for d in range(0, maxd + 1):
        cols = []
        for s in bydim[d]:
            col = {}
            for j in range(len(s)):
                f = s[:j] + s[j + 1:]
                col[index[d - 1][f]] = (-1) ** j % p
            cols.append(col)
        ranks[d] = rank_mod(cols, p)
    res = {}
    for d in range(-1, maxd + 1):
        dimC = 1 if d == -1 else len(bydim[d])
        b = dimC - ranks.get(d, 0) - ranks.get(d + 1, 0)
        if b:
            res[d] = b
    return res

def rank_mod(cols, p):
    pivots = {}
    r = 0
    for col in cols:
        col = {k: v % p for k, v in col.items() if v % p}
        while col:
            k = max(col)
            if k in pivots:
                pc = pivots[k]
                f = col[k] * pow(pc[k], p - 2, p) % p
                for kk, vv in pc.items():
                    nv = (col.get(kk, 0) - f * vv) % p
                    if nv: col[kk] = nv
                    else: col.pop(kk, None)
            else:
                pivots[k] = col; r += 1; break
    return r

def homology(P, I, primes=(2, 3, 10007), reduce=True):
    up = rel(I, P)
    if reduce:
        P2, up2 = core(P, up)
    else:
        P2, up2 = set(P), up
    if not P2:
        # core empty only if P empty
        return {p: {-1: 1} if not P else {} for p in primes}, 0
    return {p: betti(P2, up2, p) for p in primes}, len(P2)

def J(k, l, total):
    return norm(((k, 2), (l, 1)) + ((1, 0),) * (total - k - l))

def D(u, v, w, total):
    return norm(((u, 1), (v, 1), (w, 1)) + ((1, 0),) * (total - u - v - w))

def fmt(h):
    return {p: dict(sorted(v.items())) for p, v in h.items()}
