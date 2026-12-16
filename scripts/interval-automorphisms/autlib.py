"""Automorphism groups of lower intervals [0, x] (paper 5, open problem 5).

Reuses the non-unit model of the paper's verifier (common.py, read only).
Two independent counts of |Aut(down x)|:
  A: individualization-refinement with orbit-stabilizer (this file),
  B: full enumeration by common.isos (Hasse-diagram backtracking), small cases only.
Gluings (self-gluings of x) are counted at the monomial level, without the
poset down x: label-preserving automorphisms of the divisibility poset M(x)
that are local isomorphisms on every maximal block (Proposition 3.7).
"""
import collections as co
import itertools as it
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "public", "a369713-factorization-moebius",
                                "papers", "intervals", "verify"))
import common  # noqa: E402
from common import Poset, isos, wl, vec_le, nf, components, canon, parse, fmt  # noqa: E402,F401


# ------------------------------------------------------------ method A -------
def _refine(p, c1, c2):
    """Refine two colourings of the same poset in lockstep (shared relabelling).
    Returns (c1, c2) or None if they become incompatible."""
    n = len(c1)
    k = len(set(c1))
    while True:
        s1 = [(c1[i], tuple(sorted(c1[j] for j in p.lo[i])), tuple(sorted(c1[j] for j in p.up[i])))
              for i in range(n)]
        s2 = [(c2[i], tuple(sorted(c2[j] for j in p.lo[i])), tuple(sorted(c2[j] for j in p.up[i])))
              for i in range(n)]
        if co.Counter(s1) != co.Counter(s2):
            return None
        d = {v: i for i, v in enumerate(sorted(set(s1)))}
        c1 = [d[v] for v in s1]
        c2 = [d[v] for v in s2]
        k2 = len(d)
        if k2 == k:
            return c1, c2
        k = k2


def _base_colours(p):
    return [(p.r[i], len(p.lo[i]), len(p.up[i])) for i in range(len(p.el))]


def _individualize(c, pts):
    c = list(c)
    m = max(c) + 1 if c else 0
    for k, i in enumerate(pts):
        c[i] = m + k
    return c


def _is_aut(p, f):
    return all(p.lo[f[i]] == frozenset(f[j] for j in p.lo[i]) for i in range(len(f)))


def _search(p, c1, c2):
    """Find an automorphism respecting the colour correspondence c1 -> c2."""
    r = _refine(p, c1, c2)
    if r is None:
        return None
    c1, c2 = r
    cells1 = co.defaultdict(list)
    cells2 = co.defaultdict(list)
    for i, c in enumerate(c1):
        cells1[c].append(i)
    for i, c in enumerate(c2):
        cells2[c].append(i)
    big = [c for c in cells1 if len(cells1[c]) > 1]
    if not big:
        f = [0] * len(c1)
        for c, (i,) in cells1.items():
            f[i] = cells2[c][0]
        return f if _is_aut(p, f) else None
    c = min(big, key=lambda c: len(cells1[c]))
    i = cells1[c][0]
    for j in cells2[c]:
        f = _search(p, _individualize(c1, [i]), _individualize(c2, [j]))
        if f is not None:
            return f
    return None


def all_auts(p, init=None):
    """All automorphisms of p (colours init, default rank/degree data), by
    individualization-refinement enumeration."""
    c0 = init if init is not None else _base_colours(p)
    d = {v: i for i, v in enumerate(sorted(set(c0)))}
    c0 = [d[v] for v in c0]
    out = []

    def rec(c1, c2):
        r = _refine(p, c1, c2)
        if r is None:
            return
        c1, c2 = r
        cells1 = co.defaultdict(list)
        cells2 = co.defaultdict(list)
        for i, c in enumerate(c1):
            cells1[c].append(i)
        for i, c in enumerate(c2):
            cells2[c].append(i)
        big = [c for c in cells1 if len(cells1[c]) > 1]
        if not big:
            f = [0] * len(c1)
            for c, (i,) in cells1.items():
                f[i] = cells2[c][0]
            if _is_aut(p, f):
                out.append(tuple(f))
            return
        c = min(big, key=lambda c: len(cells1[c]))
        i = cells1[c][0]
        for j in cells2[c]:
            rec(_individualize(c1, [i]), _individualize(c2, [j]))
    rec(c0, c0)
    return out


def aut_order(p, fixed=()):
    """|Aut(p)| (or of the pointwise stabilizer of `fixed`) by orbit-stabilizer along a
    base chosen from refined cells."""
    base = list(fixed)
    order = 1
    c0 = _base_colours(p)
    d = {v: i for i, v in enumerate(sorted(set(c0)))}
    c0 = [d[v] for v in c0]
    while True:
        c, _ = _refine(p, _individualize(c0, base), _individualize(c0, base))
        cells = co.defaultdict(list)
        for i, x in enumerate(c):
            cells[x].append(i)
        big = [x for x in cells if len(cells[x]) > 1]
        if not big:
            return order
        cell = cells[min(big, key=lambda x: len(cells[x]))]
        b = cell[0]
        orbit = {b}
        gens = []
        for j in cell:
            if j in orbit:
                continue
            f = _search(p, _individualize(c0, base + [b]), _individualize(c0, base + [j]))
            if f is not None:
                gens.append(f)
                changed = True
                while changed:
                    changed = False
                    for g in gens:
                        for y in list(orbit):
                            if g[y] not in orbit:
                                orbit.add(g[y])
                                changed = True
        order *= len(orbit)
        base.append(b)


# ------------------------------------------------------------ method B -------
def aut_list(p):
    return list(isos(p, p))


def good(p, f):
    return all((len(p.el[i]) == 1) == (len(p.el[f[i]]) == 1) for i in range(len(f)))


# ------------------------------------------------------------ gluings --------
class Mono:
    """M(t): non-unit monomials dividing a member, divisibility Hasse diagram,
    labels (degree, multiplicity as a member of t)."""

    def __init__(self, t):
        self.top = t
        ms = set()
        for b in t:
            ms.update(c for c in it.product(*(range(v + 1) for v in b)) if sum(c) >= 2)
        self.el = sorted(ms, key=lambda b: (sum(b), b))
        self.idx = {b: i for i, b in enumerate(self.el)}
        self.lo = [frozenset(j for j, c in enumerate(self.el)
                             if sum(c) == sum(b) - 1 and vec_le(c, b)) for b in self.el]
        up = [set() for _ in self.el]
        for i, l in enumerate(self.lo):
            for j in l:
                up[j].add(i)
        self.up = [frozenset(u) for u in up]
        self.r = [sum(b) - 1 for b in self.el]
        self.labels = [(sum(b), t.count(b)) for b in self.el]
        self.colors = wl(self.lo, self.up, self.labels)
        self.key = (len(self.el), tuple(sorted(co.Counter(self.colors).items())))
        self.maxb = [i for i in range(len(self.el)) if not self.up[i]]


def _local_ok(m, f, i):
    """psi = f is a local isomorphism on the maximal block el[i] (Proposition 3.7)."""
    B = m.el[i]
    Bp = m.el[f[i]]
    d = sum(B)
    if d == 2:
        return True
    if sorted(v for v in B if v) == [1, 2]:
        return True        # (2,1): any degree-preserving bijection of {u2, uv}
    sigma = {}
    for c, v in enumerate(B):
        if v:
            a = list(B)
            a[c] -= 1
            img = m.el[f[m.idx[tuple(a)]]]
            diff = [x - y for x, y in zip(Bp, img)]
            if sorted(diff) != [0] * (len(diff) - 1) + [1]:
                return False
            sigma[c] = diff.index(1)
    if len(set(sigma.values())) != len(sigma):
        return False
    for D in m.el:
        if vec_le(D, B):
            img = [0] * len(B)
            for c, v in enumerate(D):
                if v:
                    img[sigma[c]] += v
            if m.el[f[m.idx[D]]] != tuple(img):
                return False
    return True


def gluings(t):
    """All self-gluings of t, as index maps on M(t)."""
    m = Mono(t)
    out = []
    init = [(m.labels[i], len(m.lo[i]), len(m.up[i])) for i in range(len(m.el))]
    for f in all_auts(m, init):
        if all(m.labels[i] == m.labels[f[i]] for i in range(len(f))) and \
                all(_local_ok(m, f, i) for i in m.maxb):
            out.append(f)
    return m, out


NINE = ["u5", "u3,u2", "u3,u3", "u4,u2", "u2v,u2", "u2v,uv", "u2v,uv2", "u2v,u2w", "u2v,u2v"]
