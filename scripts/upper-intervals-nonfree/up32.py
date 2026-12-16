#!/usr/bin/env python3
"""UP31, complete enumeration of the additive structures of W with |W| <= B.

W has distinct blocks t_1..t_k with multiplicities m (|m| = |W|).  Its additive structure is the
subspace V = ker(sigma) of Q^k (sigma(a) = sum a_i t_i); two sub-multisets a, b <= m have equal sums
iff a - b in V.  Realizable V are exactly the subspaces with V cap R^k_{>=0} = 0 and e_i - e_j not in V
(Stiemke: then V^perp contains a strictly positive vector, and a positive integer basis of V^perp
gives blocks t_i = columns).  Only V cap D matters, D = prod [-m_i, m_i]; every such trace is the
trace of a span of vectors of D, so a breadth-first search adding one vector of D at a time finds
all of them.

For every m (|m| <= B) and every realizable trace we build a representative W, compute C(W)
(the coarsening poset = upper interval [x, 1^]), and classify by isomorphism.
inv_prop(W) = set of pairs (a, b), a, b != 0 with disjoint supports, a + b <= m, a + b != m,
sigma(a) = sigma(b), up to permutations of the distinct blocks.
Usage: python3 up32.py B
"""
import sys, itertools, json
from fractions import Fraction
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
sys.argv = [sys.argv[0], sys.argv[1] if len(sys.argv) > 1 else '5', '0'] + sys.argv[2:]
from up31 import coarsening_poset, iso, wl_hash, inv_prop, is_free, types

B = int(sys.argv[1])

def compositions_sorted(n):
    """Multiplicity vectors m (non-increasing) with sum n."""
    def parts(n, mx):
        if n == 0:
            yield (); return
        for k in range(min(n, mx), 0, -1):
            for r in parts(n - k, k): yield (k,) + r
    return list(parts(n, n))

class Span:
    def __init__(self, k, rows=None):
        self.k = k; self.rows = []  # RREF rows of Fractions, with pivot columns
        self.piv = []
        for r in rows or []: self.add(r)
    def reduce(self, v):
        v = [Fraction(x) for x in v]
        for r, p in zip(self.rows, self.piv):
            if v[p] != 0:
                c = v[p]
                v = [a - c * b for a, b in zip(v, r)]
        return v
    def contains(self, v):
        return all(x == 0 for x in self.reduce(v))
    def add(self, v):
        v = self.reduce(v)
        p = next((i for i, x in enumerate(v) if x != 0), None)
        if p is None: return False
        c = v[p]; v = [x / c for x in v]
        new_rows = []
        for r in self.rows:
            if r[p] != 0:
                cc = r[p]; r = [a - cc * b for a, b in zip(r, v)]
            new_rows.append(r)
        self.rows = new_rows + [v]; self.piv = self.piv + [p]
        return True
    def copy(self):
        s = Span(self.k); s.rows = [list(r) for r in self.rows]; s.piv = list(self.piv); return s

def meets_orthant(S):
    """Does span S contain a nonzero vector >= 0 ?"""
    if not S.rows: return False
    Bm = np.array([[float(x) for x in r] for r in S.rows])
    r, k = Bm.shape
    # variables y in R^r; constraints  -yB <= 0,  sum(yB) = 1
    res = linprog(np.zeros(r), A_ub=-Bm.T, b_ub=np.zeros(k),
                  A_eq=Bm.sum(axis=1).reshape(1, r), b_eq=[1.0], bounds=[(None, None)] * r,
                  method='highs')
    return res.status == 0

def valid(S, k):
    if meets_orthant(S): return False
    for i in range(k):
        for j in range(i + 1, k):
            e = [0] * k; e[i] = 1; e[j] = -1
            if S.contains(e): return False
    return True

def trace(S, D):
    return frozenset(d for d in D if S.contains(d))

def canon_trace(tr, m):
    k = len(m); best = None
    for p in itertools.permutations(range(k)):
        if any(m[p[i]] != m[i] for i in range(k)): continue
        t = tuple(sorted(tuple(d[p[i]] for i in range(k)) for d in tr))
        if best is None or t < best: best = t
    return best

def representative(S, m):
    """Blocks t_i (columns of a positive integer matrix with kernel span S)."""
    k = len(m)
    import sympy
    if S.rows:
        Mt = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) for x in r] for r in S.rows])
        N = [list(v.T) for v in Mt.nullspace()]
    else:
        N = [[1 if j == i else 0 for j in range(k)] for i in range(k)]
    # strictly positive p in span N: maximise t, p = zN, p_i >= t, |z| bounded
    d = len(N); Nf = np.array([[float(x) for x in r] for r in N])
    c = np.zeros(d + 1); c[-1] = -1
    A = np.hstack([-Nf.T, np.ones((k, 1))])
    res = linprog(c, A_ub=A, b_ub=np.zeros(k), bounds=[(-10, 10)] * d + [(None, 1)], method='highs')
    z = [Fraction(x).limit_denominator(1000) for x in res.x[:d]]
    p = [sum(z[j] * sympy_frac(N[j][i]) for j in range(d)) for i in range(k)]
    assert all(x > 0 for x in p), p
    rows = [p]
    for j in range(d):
        Nj = [sympy_frac(x) for x in N[j]]
        cst = 1 + max(abs(Nj[i]) / p[i] for i in range(k))
        rows.append([cst * p[i] + Nj[i] for i in range(k)])
    # integer scaling
    from math import lcm
    den = 1
    for r in rows:
        for x in r: den = lcm(den, x.denominator)
    rows = [[int(x * den) for x in r] for r in rows]
    cols = [tuple(rows[a][i] for a in range(len(rows))) for i in range(k)]
    W = []
    for i in range(k): W += [cols[i]] * m[i]
    return tuple(sorted(W, reverse=True))

def sympy_frac(x):
    if isinstance(x, int): return Fraction(x)
    return Fraction(int(x.p), int(x.q))

def main():
    reps = {}  # (inv_prop) -> W
    total_traces = 0
    for n in range(1, B + 1):
        for m in compositions_sorted(n):
            k = len(m)
            D = [d for d in itertools.product(*[range(-x, x + 1) for x in m]) if any(d)]
            D_half = [d for d in D if next(x for x in d if x != 0) > 0]
            seen = {}
            start = Span(k)
            queue = [start]; seen[canon_trace(trace(start, D), m)] = start
            while queue:
                S = queue.pop()
                for d in D_half:
                    if S.contains(d): continue
                    S2 = S.copy(); S2.add(d)
                    tr = trace(S2, D)
                    key = canon_trace(tr, m)
                    if key in seen: continue
                    if not valid(S2, k):
                        seen[key] = None; continue
                    seen[key] = S2; queue.append(S2)
            good = [S for S in seen.values() if S is not None]
            total_traces += len(good)
            for S in good:
                W = representative(S, m)
                # sanity: the trace of W equals the trace of S
                ts, mm = types(W)
                ip = inv_prop(W)
                if ip not in reps: reps[ip] = W
            print(f"m={m}: {len(good)} realizable traces", flush=True)
    print(f"B={B}: {total_traces} traces, {len(reps)} distinct inv_prop", flush=True)
    buckets = defaultdict(list); classes = []
    for ip, W in reps.items():
        P = coarsening_poset(W); h = wl_hash(P)
        found = None
        for ci in buckets[h]:
            if iso(classes[ci]['P'], P) is not None: found = ci; break
        if found is None:
            found = len(classes); classes.append({'P': P, 'items': []}); buckets[h].append(found)
        classes[found]['items'].append((ip, W))
    print(f"{len(classes)} isomorphism classes of C(W)")
    out = []
    for c in classes:
        frees = [is_free(W) for _, W in c['items']]
        out.append({'size': len(c['P'][0]), 'n_inv': len(c['items']),
                    'mus': sorted(set(tuple(sorted(types(W)[1], reverse=True)) for _, W in c['items'])),
                    'free': [any(frees), not all(frees)],
                    'items': [[[list(x) for x in ip[0:1]] + [list(map(list, pr)) for pr in ip[1]],
                               [list(b) for b in W]] for ip, W in c['items']]})
    json.dump(out, open(f"classes32_B{B}.json", "w"))
    for c in out:
        if c['n_inv'] > 1:
            print('class size', c['size'], 'mus', c['mus'], 'free/nonfree', c['free'], 'n_inv', c['n_inv'])
            for it in c['items']: print('    ', it)
    mixed = [c for c in out if c['free'][0] and c['free'][1]]
    print('classes with both free and non-free W:', len(mixed))

if __name__ == '__main__':
    main()
