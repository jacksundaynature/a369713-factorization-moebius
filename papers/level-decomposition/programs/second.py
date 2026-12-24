"""Second program for p_i and A_i (no import from core.py / abs_chain.py). usage: second.py k [ctrl1|ctrl2]
Differences from graded.py:
 - weights are propagated from {(k,k)} downwards, level by level (graded.py: memoized recursion from the bottom);
 - inverses on a level are products over the blue classes, each from the explicit kernel of nonconsecutive lowerings (Lemma 3.1/3.2),
   not from packings; thin values are K_1^{-1}(X,empty);
 - level-changing c(Z,Q) come from the constructed set of ALL states that fit into Z (fillings of single blocks, merged with
   duplicate removal), not from a packing search. A state is one integer with a 5-bit counter per block type.
Controls: ctrl1 = allow consecutive supports; ctrl2 = forget the atom (0,2)."""
import sys, time
from functools import lru_cache
from collections import defaultdict
k = int(sys.argv[1]); ctrl = sys.argv[2] if len(sys.argv) > 2 else ""
t0 = time.time(); B = 5
atoms = [(2, 0), (1, 1), (0, 2)]
types = atoms + [(x, y) for y in range(1, k + 1) for x in range(1, k + 1) if x + y >= 3]
unit = {v: 1 << (B * i) for i, v in enumerate(types)}
AM = (1 << 3 * B) - 1; HI = sum((2 ** B - 2) << (B * i) for i in range(3))   # atom counters; "counter >= 2" bits
def decode(s):
    out = []; i = 0
    while s:
        n = s & (2 ** B - 1); out += [types[i]] * n; s >>= B; i += 1
    return out
usable = [v for v in types if not (ctrl == "ctrl2" and v == (0, 2))]
@lru_cache(maxsize=None)
def fill(x, y, start=0):
    """all multisets of usable types[start:] with sum <= (x,y), atoms at most once"""
    out = {0}
    for i in range(start, len(usable)):
        v = usable[i]
        if v[0] <= x and v[1] <= y:
            for r in fill(x - v[0], y - v[1], i + (v in atoms)): out.add(r + unit[v])
    return frozenset(out)
def down(blocks):
    cur = {0}
    for v in blocks:
        f = fill(*v); cur = {s for a in cur for b in f if not ((s := a + b) & HI)}
    return cur
def crow(blocks):
    c = defaultdict(int)
    for s in down(blocks):
        c[s & ~AM] += -1 if bin(s & AM).count("1") & 1 else 1
    return c
@lru_cache(maxsize=None)
def lowered(m, thin):
    """kernel row of one blue class: dict m' -> sign; m sorted tuple of reds"""
    vals = sorted(set(v for v in m if v >= 2)); cnt = {v: m.count(v) for v in vals}; out = {}
    def rec(i, prev, r):
        if i == len(vals):
            new = []; sg = 1
            for v in set(m):
                rv = r.get(v, 0); new += [v] * (cnt.get(v, m.count(v)) - rv)
                if thin and v == 2: sg *= (-1) ** rv
                else: new += [v - 1] * rv
            out[tuple(sorted(new))] = sg; return
        v = vals[i]; rec(i + 1, prev, r)
        if prev == v - 1 and ctrl != "ctrl1": return
        for rv in range(1, (1 if thin and v == 2 else cnt[v]) + 1): rec(i + 1, v, {**r, v: rv})
    rec(0, None, {}); return out
@lru_cache(maxsize=None)
def inv(m, thin):
    out = defaultdict(int); out[m] = 1
    for q, s in lowered(m, thin).items():
        if q != m:
            for z, x in inv(q, thin).items(): out[z] -= s * x
    return {z: x for z, x in out.items() if x}
def theta(bl): return sum(2 * y - 1 for _, y in bl if y >= 2)
levels = defaultdict(dict)   # theta -> state -> ([signed poly],[abs poly]) as dicts i->value
levels[2 * k - 1][unit[(k, k)]] = ({0: 1}, {0: 1})
def add(d, key, p, q, f, sh):
    e = d.get(key)
    if e is None: e = d[key] = ({}, {})
    for i, x in p.items(): e[0][i + sh] = e[0].get(i + sh, 0) + f * x
    for i, x in q.items(): e[1][i + sh] = e[1].get(i + sh, 0) + abs(f) * x
nz = 0
for h in range(2 * k - 1, 0, -1):
    zs = {}
    for X, (p, q) in levels.pop(h, {}).items():
        cl = defaultdict(list)
        for x, y in decode(X): cl[y].append(x)
        prod = {0: 1}
        for y, m in cl.items():
            iv = inv(tuple(sorted(m)), y == 1)
            prod = {s + sum(unit[(x, y)] for x in z): f * g for s, f in prod.items() for z, g in iv.items()}
        for Z, f in prod.items(): add(zs, Z, p, q, f, 0)
    for Z, (p, q) in zs.items():
        nz += 1; bl = decode(Z)
        for Q, c in crow(bl).items():
            if c:
                hq = theta(decode(Q))
                if hq < h: add(levels[hq], Q, p, q, -c, 1)
P, A = defaultdict(int), defaultdict(int)
for X, (p, q) in levels[0].items():
    om = inv(tuple(sorted(x for x, _ in decode(X))), True).get((), 0)
    for i, x in p.items(): P[i] += om * x
    for i, x in q.items(): A[i] += abs(om) * x
n = max(A) + 1; P = [P[i] for i in range(n)]; A = [A[i] for i in range(n)]
print(f"k={k} {ctrl} sum p={sum(P)} A={sum(A)} sum|p_i|={sum(map(abs, P))} level states={nz} t={time.time()-t0:.1f}s")
print("  p_i ", P); print("  A_i ", A, flush=True)
