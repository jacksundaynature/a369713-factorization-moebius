"""Symbolic linear expressions over the parameters of a state, and the pattern oracle.

A state x of shape k (k slots), flag fx, slack s has parameters (r_0..r_{k-1}, s).
D (k=3): slots sorted r0 <= r1 <= r2; basis (r0, g, h, s) with g = r1-r0, h = r2-r1.
J (k=2): slots (pair block, lone block); basis (r0, r1, s).
U (k=1): basis (r0, s).

PATTERN (Cd, Cs) of (x, a): shape, fx, and the truncations trunc(v, C) = max(-C, min(C, v)) of
  D: r0, r1, r2, g, h, g+h at Cd;  s, g-s, h-s, g+h-s at Cs
  J: r0, r1 at Cd;  s at Cs
  U: r0 at Cd;  s at Cs
The oracle decides a linear comparison only if it holds for every integer point with the given pattern
(sound interval reasoning over combinations of the pattern forms); otherwise it raises Undetermined.
"""
import itertools, os
MUT = os.environ.get('MUT', '')
from functools import lru_cache

class Undetermined(Exception):
    pass

def trunc(v, C): return max(-C, min(C, v))

FORMS = {
    3: [((1, 0, 0, 0), 'd'), ((1, 1, 0, 0), 'd'), ((1, 1, 1, 0), 'd'), ((0, 1, 0, 0), 'd'), ((0, 0, 1, 0), 'd'),
        ((0, 1, 1, 0), 'd'), ((0, 0, 0, 1), 's'), ((0, 1, 0, -1), 's'), ((0, 0, 1, -1), 's'), ((0, 1, 1, -1), 's')],
    2: [((1, 0, 0), 'd'), ((0, 1, 0), 'd'), ((0, 0, 1), 's')],
    1: [((1, 0), 'd'), ((0, 1), 's')],
}

def basis_point(k, r, s):
    if k == 3: return (r[0], r[1] - r[0], r[2] - r[1], s)
    return tuple(r) + (s,)

def pattern_of(k, fx, r, s, Cd, Cs):
    p = basis_point(k, r, s)
    obs = []
    for vec, kind in FORMS[k]:
        v = sum(a*b for a, b in zip(vec, p))
        obs.append(trunc(v, Cd if kind == 'd' else Cs))
    return (k, fx, tuple(obs))

def intervals(pat, Cd, Cs):
    k, fx, obs = pat
    out = []
    for (vec, kind), v in zip(FORMS[k], obs):
        C = Cd if kind == 'd' else Cs
        lo = None if v == -C else v
        hi = None if v == C else v
        if MUT == 'oracle_exact':   # deliberately unsound: saturated value read as exact
            lo = hi = v
        out.append((vec, lo, hi))
    # nonnegativity of the basis variables (r0, g, h, s / r0, r1, s / r0, s)
    n = len(FORMS[k][0][0])
    for t in range(n):
        out.append((tuple(1 if u == t else 0 for u in range(n)), 0, None))
    return out

@lru_cache(None)
def combos(k, e, maxterms=3):
    """all ways to write basis vector e as sum of m_t * form_t, m_t in {+-1,+-2}, <= maxterms terms
    (forms indexed as in intervals(): pattern forms then nonnegativity forms)"""
    n = len(FORMS[k][0][0])
    vecs = [v for v, kind in FORMS[k]] + [tuple(1 if u == t else 0 for u in range(n)) for t in range(n)]
    res = []
    if all(x == 0 for x in e): return [()]
    for m in range(1, maxterms + 1):
        for idx in itertools.combinations(range(len(vecs)), m):
            for mult in itertools.product((-2, -1, 1, 2), repeat=m):
                tot = [0]*n
                for i, mu in zip(idx, mult):
                    for u in range(n): tot[u] += mu*vecs[i][u]
                if tuple(tot) == e: res.append(tuple(zip(idx, mult)))
    return res

class Oracle:
    def __init__(self, pat, Cd, Cs):
        self.pat = pat; self.k = pat[0]
        self.iv = intervals(pat, Cd, Cs)
        self.cache = {}
    def bounds(self, e, const):
        key = e
        if key not in self.cache:
            lo_best, hi_best = None, None
            for cmb in combos(self.k, e):
                lo, hi = 0, 0
                for i, mu in cmb:
                    _, l, h = self.iv[i]
                    if mu > 0:
                        lo = None if (lo is None or l is None) else lo + mu*l
                        hi = None if (hi is None or h is None) else hi + mu*h
                    else:
                        lo = None if (lo is None or h is None) else lo + mu*h
                        hi = None if (hi is None or l is None) else hi + mu*l
                if lo is not None and (lo_best is None or lo > lo_best): lo_best = lo
                if hi is not None and (hi_best is None or hi < hi_best): hi_best = hi
            self.cache[key] = (lo_best, hi_best)
        lo, hi = self.cache[key]
        return (None if lo is None else lo + const, None if hi is None else hi + const)
    def ge0(self, e, const):
        lo, hi = self.bounds(e, const)
        if lo is not None and lo >= 0: return True
        if hi is not None and hi < 0: return False
        raise Undetermined((self.pat, e, const, lo, hi))
    def eq0(self, e, const):
        lo, hi = self.bounds(e, const)
        if lo is not None and hi is not None and lo == 0 and hi == 0: return True
        if (lo is not None and lo > 0) or (hi is not None and hi < 0): return False
        raise Undetermined((self.pat, e, const, lo, hi, 'eq'))

class Lin:
    """linear expression: coefficients over the k slot variables and s (slot coordinates), plus constant"""
    __slots__ = ('c', 'k0', 'O')
    def __init__(self, c, k0, O):
        self.c = tuple(c); self.k0 = k0; self.O = O
    def _co(self, o):
        if isinstance(o, Lin): return o.c, o.k0
        return (0,)*len(self.c), o
    def __add__(self, o):
        c, k = self._co(o); return Lin([a + b for a, b in zip(self.c, c)], self.k0 + k, self.O)
    __radd__ = __add__
    def __sub__(self, o):
        c, k = self._co(o); return Lin([a - b for a, b in zip(self.c, c)], self.k0 - k, self.O)
    def __rsub__(self, o):
        c, k = self._co(o); return Lin([b - a for a, b in zip(self.c, c)], k - self.k0, self.O)
    def __neg__(self): return Lin([-a for a in self.c], -self.k0, self.O)
    def __mul__(self, m):
        assert isinstance(m, int); return Lin([m*a for a in self.c], m*self.k0, self.O)
    __rmul__ = __mul__
    def _basis(self):
        c = self.c; k = len(c) - 1
        if k == 3:  # slot coords (r0,r1,r2,s) -> basis (r0,g,h,s)
            return (c[0] + c[1] + c[2], c[1] + c[2], c[2], c[3])
        return c
    def _ge0(self): return self.O.ge0(self._basis(), self.k0)
    def __ge__(self, o): return (self - o)._ge0()
    def __gt__(self, o): return (self - o - 1)._ge0()
    def __le__(self, o): return (o - self)._ge0() if isinstance(o, Lin) else (-(self - o))._ge0()
    def __lt__(self, o): return (-(self - o) - 1)._ge0()
    def __eq__(self, o):
        d = self - o; return self.O.eq0(d._basis(), d.k0)
    def __ne__(self, o): return not self.__eq__(o)
    __hash__ = None
    def __bool__(self): raise TypeError('truth value of Lin')
    def __repr__(self): return 'Lin(%s,%d)' % (self.c, self.k0)

def sym_ctx(pat, cs, Cd, Cs):
    """symbolic context for a pattern; cs = slot blue counts"""
    k, fx, obs = pat
    O = Oracle(pat, Cd, Cs)
    n = k + 1
    r = [Lin([1 if u == i else 0 for u in range(n)], 0, O) for i in range(k)]
    s = Lin([1 if u == k else 0 for u in range(n)], 0, O)
    return (r, list(cs), fx, s)

CS = {3: [1, 1, 1], 2: [2, 1], 1: [3]}
