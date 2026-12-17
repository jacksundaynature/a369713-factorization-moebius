"""Relation types of a multiset of letters with multiplicities lam = (l_1..l_d).

A sum equation between two sub-multisets of the content is delta . a = 0 with delta in the box
|delta_i| <= l_i.  Everything about the intervals we study (U(T), lower intervals of Z) depends only on
the set  box ∩ ker(a).  Put V = span(box ∩ ker a); then box ∩ V = box ∩ ker a, V is spanned by box
vectors, and V contains no nonzero vector >= 0 (values are nonzero vectors in N^c, so a nonneg nonzero
combination cannot vanish).  Conversely every such V is realized: by Stiemke's lemma V^perp contains a
strictly positive p; the values a_i = (p_i, b_1i + M p_i, ..., b_ri + M p_i) for a basis b of V^perp and
large M are in N^{r+1}, nonzero, and their kernel is exactly V.  Distinct letters need e_i - e_j not in V.
So the finitely many relation types are the subspaces spanned by box vectors with V ∩ R_{>=0}^d = 0 and
e_i-e_j not in V; we enumerate them all (BFS over spans) and give one representative each.
Second method (check): for d<=2 compare with the direct list of ratios i*a=j*b (see __main__)."""
from fractions import Fraction
import itertools

def rref(rows, d):
    M = [list(map(Fraction, r)) for r in rows]
    out = []; col = 0; r = 0
    for col in range(d):
        piv = None
        for i in range(r, len(M)):
            if M[i][col] != 0: piv = i; break
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]; M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return tuple(tuple(row) for row in M[:r])

def in_span(R, v, d):
    v = list(map(Fraction, v))
    for row in R:
        c = next(i for i in range(d) if row[i] != 0)
        if v[c] != 0:
            f = v[c]; v = [a - f * b for a, b in zip(v, row)]
    return all(x == 0 for x in v)

def perp_basis(R, d):
    if not R: return [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
    pivs = [next(i for i in range(d) if row[i] != 0) for row in R]
    free = [j for j in range(d) if j not in pivs]
    # V = row space of R; V^perp = null space of R
    basis = []
    for f in free:
        x = [Fraction(0)] * d; x[f] = Fraction(1)
        for row, p in zip(R, pivs): x[p] = -row[f]
        basis.append(x)
    out = []
    for x in basis:
        den = 1
        for t in x: den = den * t.denominator // __import__('math').gcd(den, t.denominator)
        out.append(tuple(int(t * den) for t in x))
    return out

def nonneg_in(R, d):
    """exact: does span(R) contain a nonzero vector >=0 ?  Fourier-Motzkin on t with x=t.R"""
    k = len(R)
    if k == 0: return False
    # constraints: sum_j t_j R_j[i] >= 0 for all i ; sum_i sum_j t_j R_j[i] = 1  (as two inequalities)
    cons = []
    for i in range(d): cons.append(([R[j][i] for j in range(k)], Fraction(0)))  # a.t >= b
    tot = [sum(R[j][i] for i in range(d)) for j in range(k)]
    cons.append((tot, Fraction(1))); cons.append(([-t for t in tot], Fraction(-1)))
    for var in range(k):
        pos = [c for c in cons if c[0][var] > 0]; neg = [c for c in cons if c[0][var] < 0]
        zer = [c for c in cons if c[0][var] == 0]
        new = list(zer)
        for (a1, b1) in pos:
            for (a2, b2) in neg:
                l1 = -a2[var]; l2 = a1[var]
                new.append(([l1 * x + l2 * y for x, y in zip(a1, a2)], l1 * b1 + l2 * b2))
        # dedupe
        seen = set(); cons = []
        for a, b in new:
            key = (tuple(a), b)
            if key not in seen: seen.add(key); cons.append((a, b))
    return all(b <= 0 for a, b in cons)   # all coefficients zero now: need 0 >= b

def representative(R, d):
    P = perp_basis(R, d)
    r = len(P)
    p = None
    for Rg in range(1, 40):
        for c in itertools.product(range(-Rg, Rg + 1), repeat=r):
            if max(abs(t) for t in c) != Rg and Rg > 1: continue
            v = [sum(c[j] * P[j][i] for j in range(r)) for i in range(d)]
            if all(x > 0 for x in v): p = v; break
            if all(x < 0 for x in v): p = [-x for x in v]; break
        if p: break
    assert p, ('no positive vector found', R)
    rows = [p]
    for b in P:
        M = 0
        while any(b[i] + M * p[i] <= 0 for i in range(d)): M += 1
        rows.append([b[i] + M * p[i] for i in range(d)])
    vals = [tuple(row[i] for row in rows) for i in range(d)]
    return vals

def box_vectors(lam):
    d = len(lam); out = []
    for v in itertools.product(*[range(-l, l + 1) for l in lam]):
        if not any(v): continue
        if any(x > 0 for x in v) and any(x < 0 for x in v):
            # one of each +-pair: first nonzero positive
            fz = next(x for x in v if x != 0)
            if fz > 0: out.append(v)
    return out

def reltypes(lam):
    d = len(lam); vecs = box_vectors(lam)
    eq = [tuple(1 if t == i else (-1 if t == j else 0) for t in range(d)) for i in range(d) for j in range(i + 1, d)]
    ok = lambda R: not nonneg_in(R, d) and not any(in_span(R, e, d) for e in eq)
    layer = {(): None}; allsp = [()]
    while layer:
        nxt = {}
        for R in layer:
            for v in vecs:
                if R and in_span(R, v, d): continue
                R2 = rref(list(R) + [v], d)
                if R2 in nxt or len(R2) >= d: continue
                if ok(R2): nxt[R2] = None
        allsp += list(nxt); layer = nxt
    return [(R, representative(R, d) if R else [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]) for R in allsp]

if __name__ == '__main__':
    import sys
    from math import gcd
    # second method for d=2: types are 'none' and each reduced ratio i*a=j*b, 1<=i<=l1, 1<=j<=l2, (i,j) != (1,1)
    for lam in [(1, 1), (2, 1), (2, 2), (3, 1), (4, 2), (5, 1), (3, 2), (5, 2)]:
        n = len(reltypes(lam))
        ratios = {(i // gcd(i, j), j // gcd(i, j)) for i in range(1, lam[0] + 1) for j in range(1, lam[1] + 1)} - {(1, 1)}
        print(lam, n, 1 + len(ratios), 'OK' if n == 1 + len(ratios) else 'MISMATCH')
    for lam in [(1, 1, 1), (2, 1, 1), (3, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1), (4, 1, 1), (2, 2, 1)]:
        print(lam, len(reltypes(lam)))
