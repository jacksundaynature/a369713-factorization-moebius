"""Exact affine arithmetic and rational Fourier--Motzkin refutation.

Rows encode sum(row[i]*x[i]) + row[-1] >= 0.  No floating point,
external solver, integer relaxation heuristic, or bounded sampling is used.
"""
from fractions import Fraction
from math import gcd
from functools import reduce
from collections import Counter


def primitive(row):
    d = reduce(gcd, row, 0)
    return tuple(v // d for v in row) if d else tuple(row)


def integral(row):
    den = 1
    for v in row:
        den = den * v.denominator // gcd(den, v.denominator)
    return primitive(tuple(int(v * den) for v in row))


def simplify(rows):
    # Equal left-hand sides: retain the strongest lower bound.
    out = {}
    for row in rows:
        row = primitive(row)
        if not any(row[:-1]):
            if row[-1] < 0:
                return None
            continue
        a, c = row[:-1], row[-1]
        if a not in out or c < out[a]:
            out[a] = c
    return tuple(a + (c,) for a, c in sorted(out.items()))


def infeasible(rows):
    """Complete feasibility decision for the rational closed polyhedron."""
    rows = simplify(rows)
    while rows:
        n = len(rows[0]) - 1
        j = min(range(n), key=lambda j:
                sum(r[j] > 0 for r in rows) * sum(r[j] < 0 for r in rows))
        pos = [r for r in rows if r[j] > 0]
        neg = [r for r in rows if r[j] < 0]
        new = [r[:j] + r[j+1:] for r in rows if r[j] == 0]
        for p in pos:
            for q in neg:
                d = gcd(p[j], -q[j])
                ap, aq = -q[j] // d, p[j] // d
                new.append(tuple(ap*p[i] + aq*q[i] for i in range(n+1) if i != j))
        rows = simplify(new)
    return rows is None


def form_matrix(k):
    if k == 3:
        return ((1,0,0,0),(1,1,0,0),(1,1,1,0),(0,1,0,0),(0,0,1,0),
                (0,1,1,0),(0,0,0,1),(0,1,0,-1),(0,0,1,-1),(0,1,1,-1))
    return tuple(tuple(int(i == j) for i in range(k+1)) for j in range(k+1))


def constraints(t):
    k, flag, obs = t
    n = k+1
    caps = (4,)* (6 if k == 3 else k) + (6,)* (4 if k == 3 else 1)
    rows, eqs = [], []
    for a, v, cap in zip(form_matrix(k), obs, caps):
        if abs(v) < cap:
            eqs.append(a + (-v,))
            rows.extend([a + (-v,), tuple(-c for c in a) + (v,)])
        elif v == cap:
            rows.append(a + (-cap,))
        else:
            assert v == -cap
            rows.append(tuple(-c for c in a) + (-cap,))
    rows.extend(tuple(int(i == j) for i in range(n)) + (0,) for j in range(n))
    return tuple(rows), tuple(eqs)


class Undecided(Exception):
    pass


class Oracle:
    def __init__(self, t, representative):
        self.t, self.rep = t, tuple(representative)
        self.n = t[0]+1
        self.raw_rows, eqs = constraints(t)
        assert all(sum(a*b for a,b in zip(r[:-1], self.rep))+r[-1] >= 0 for r in self.raw_rows)
        # Rational RREF expresses original coordinates in free coordinates.
        mat = [list(map(Fraction, row)) for row in eqs]
        pivots = []
        for j in range(self.n):
            idx = next((i for i in range(len(pivots),len(mat)) if mat[i][j]), None)
            if idx is None:
                continue
            p = len(pivots)
            mat[p], mat[idx] = mat[idx], mat[p]
            v = mat[p][j]
            mat[p] = [x/v for x in mat[p]]
            for i in range(len(mat)):
                if i != p and mat[i][j]:
                    v = mat[i][j]
                    mat[i] = [x-v*y for x,y in zip(mat[i],mat[p])]
            pivots.append(j)
        assert all(any(row[:-1]) or row[-1] == 0 for row in mat)
        free = [j for j in range(self.n) if j not in pivots]
        self.dimension = len(free)
        sub = [None]*self.n
        for q,j in enumerate(free):
            sub[j] = tuple(Fraction(int(i == q)) for i in range(len(free))) + (Fraction(0),)
        for q,j in enumerate(pivots):
            sub[j] = tuple(-mat[q][i] for i in free) + (-mat[q][-1],)
        self.sub = tuple(sub)
        self.rows = simplify(self.reduce(r) for r in self.raw_rows)
        assert self.rows is not None
        self.cache = {}
        self.reduced_cache = {}
        self.stats = Counter()
        self.queries = []

    def reduce(self, row):
        return integral(tuple(sum(Fraction(row[i])*self.sub[i][j] for i in range(self.n))
                              + (row[-1] if j == self.dimension else 0)
                              for j in range(self.dimension+1)))

    def prove_empty(self, extras):
        self.stats['fm_calls'] += 1
        return infeasible(self.rows + tuple(self.reduce(e) for e in extras))

    def compare(self, row, relation):
        self.stats['comparisons'] += 1
        row = tuple(row)
        key = (relation, row)
        if key in self.cache:
            self.stats['cache_hits'] += 1
            return self.cache[key]
        value = sum(a*b for a,b in zip(row[:-1],self.rep))+row[-1]
        answer = value >= 0 if relation == 'ge' else value == 0
        reduced = self.reduce(row)
        if not any(reduced[:-1]):
            actual = reduced[-1] >= 0 if relation == 'ge' else reduced[-1] == 0
            assert answer == actual
            self.stats['constant_queries'] += 1
        else:
            redkey = (relation, reduced, answer)
            if redkey not in self.reduced_cache:
                neg = tuple(-v for v in row)
                minus_one = row[:-1] + (row[-1]-1,)
                neg_minus_one = neg[:-1] + (neg[-1]-1,)
                if relation == 'ge':
                    ok = self.prove_empty([neg_minus_one] if answer else [row])
                elif answer:
                    ok = self.prove_empty([minus_one]) and self.prove_empty([neg_minus_one])
                else:
                    ok = self.prove_empty([row, neg])
                if not ok:
                    raise Undecided((self.t, relation, row, answer))
                self.reduced_cache[redkey] = True
            self.stats['nonconstant_queries'] += 1
        self.cache[key] = answer
        self.queries.append((relation, row, answer))
        return answer


class Aff:
    __slots__ = ('o', 'v')
    __hash__ = None

    def __init__(self, oracle, vector):
        self.o, self.v = oracle, tuple(vector)

    @classmethod
    def const(cls, o, value):
        return cls(o, (0,)*o.n + (value,))

    def coerce(self, other):
        if isinstance(other, int):
            return Aff.const(self.o,other)
        assert isinstance(other,Aff) and other.o is self.o
        return other

    def __add__(self, other):
        other = self.coerce(other)
        return Aff(self.o, tuple(a+b for a,b in zip(self.v,other.v)))
    __radd__ = __add__

    def __neg__(self):
        return Aff(self.o, tuple(-v for v in self.v))

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __ge__(self, other):
        return self.o.compare((self-self.coerce(other)).v, 'ge')

    def __le__(self, other):
        return self.coerce(other) >= self

    def __gt__(self, other):
        return self-self.coerce(other) >= 1

    def __lt__(self, other):
        return self.coerce(other)-self >= 1

    def __eq__(self, other):
        return self.o.compare((self-self.coerce(other)).v, 'eq')

    def __bool__(self):
        raise TypeError('Affine values cannot be truth tested')

    def __int__(self):
        raise TypeError('Affine values cannot be converted to integers')

    def __float__(self):
        raise TypeError('Affine values cannot be converted to floats')

    def __index__(self):
        raise TypeError('Affine values cannot be used as indices')
