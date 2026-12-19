#!/usr/bin/env python3
"""Independent enumeration of enriched types of reduced sum-free rank-four pairs.

Usage: python3 enum4.py N OUTFILE   (N = |W| in 5..8)

For every ordered multiplicity vector m (colours 1..d, values x_1<...<x_d) and every
base colour partition E of W into N-4 classes of size >= 2, a depth-first search over
rational row spaces S (equalities between linear forms in x) is run.  A node S is kept
if ker S meets the open cone 0<x_1<...<x_d (exact simplex over the rationals).  At every
node a generic integer witness x is produced (genericity: v.x=0 implies v in S for every
difference v of sub-multiset sums of W), and the enriched type of (W, sums(E)) is
computed by brute force from the integers.  Children: force another colour partition H
to be a realization (all bijections of classes), or force two rank-3 families of D with
the same content to be equivalent (all bijections of groups).
"""
import sys, itertools, random, json, time
from fractions import Fraction
from math import gcd
import numpy as np

random.seed(12345)

# ---------------------------------------------------------------- combinatorics
def compositions(n):
    if n == 0:
        yield ()
        return
    for a in range(1, n + 1):
        for rest in compositions(n - a):
            yield (a,) + rest

def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]

def color_partitions(Wc, k):
    res = set()
    for P in set_partitions(list(range(len(Wc)))):
        if len(P) != k or any(len(b) < 2 for b in P):
            continue
        res.add(tuple(sorted(tuple(sorted(Wc[i] for i in b)) for b in P)))
    return sorted(res)

_class_opts = {}
def class_options(C):
    """All collections of disjoint groups (size>=2) inside the multiset C (as sorted tuples)."""
    if C in _class_opts:
        return _class_opts[C]
    res = set()
    idx = list(range(len(C)))
    for r in range(len(C) + 1):
        for sub in itertools.combinations(idx, r):
            for P in set_partitions(list(sub)):
                if any(len(b) < 2 for b in P):
                    continue
                res.add(tuple(sorted(tuple(sorted(C[i] for i in b)) for b in P)))
    _class_opts[C] = sorted(res)
    return _class_opts[C]

def cvec(group, d):
    v = [0] * d
    for c in group:
        v[c] += 1
    return v

# ---------------------------------------------------------------- integer RREF
def prim(v):
    g = 0
    for a in v:
        g = gcd(g, a)
    if g == 0:
        return None
    v = [a // g for a in v]
    for a in v:
        if a != 0:
            if a < 0:
                v = [-b for b in v]
            break
    return v

class Space:
    """Row space over Q, rows kept as primitive integer RREF rows (canonical)."""
    __slots__ = ("rows",)  # dict pivot -> row(list)
    def __init__(self, rows=None):
        self.rows = dict(rows) if rows else {}
    def copy(self):
        return Space({p: r[:] for p, r in self.rows.items()})
    def reduce(self, v):
        v = list(v)
        for p, r in self.rows.items():
            if v[p] != 0:
                a, b = r[p], v[p]
                v = [a * vi - b * ri for vi, ri in zip(v, r)]
                g = 0
                for t in v:
                    g = gcd(g, t)
                if g > 1:
                    v = [t // g for t in v]
        return v
    def contains(self, v):
        return all(a == 0 for a in self.reduce(v))
    def add(self, v):
        v = self.reduce(v)
        v = prim(v)
        if v is None:
            return False
        p = next(i for i, a in enumerate(v) if a != 0)
        for q, r in list(self.rows.items()):
            if r[p] != 0:
                a, b = v[p], r[p]
                r2 = prim([a * ri - b * vi for ri, vi in zip(r, v)])
                self.rows[q] = r2
        self.rows[p] = v
        return True
    def key(self):
        return tuple(tuple(self.rows[p]) for p in sorted(self.rows))
    def kernel_basis(self, d):
        piv = sorted(self.rows)
        free = [j for j in range(d) if j not in self.rows]
        basis = []
        for f in free:
            vec = [Fraction(0)] * d
            vec[f] = Fraction(1)
            for p in piv:
                r = self.rows[p]
                vec[p] = Fraction(-r[f], r[p])
            den = 1
            for a in vec:
                den = den * a.denominator // gcd(den, a.denominator)
            basis.append([int(a * den) for a in vec])
        return basis

# ---------------------------------------------------------------- exact LP
def lp_feasible(rows, d):
    """Find x with A x = 0, x_j = s_1+...+s_j, s_i >= 1. Return x (Fractions) or None."""
    if not rows:
        return [Fraction(j + 1) for j in range(d)]
    # B = A L, where (L s)_j = sum_{i<=j} s_i  => B[r][i] = sum_{j>=i} A[r][j]
    B = []
    for a in rows:
        suf = [0] * d
        acc = 0
        for j in range(d - 1, -1, -1):
            acc += a[j]
            suf[j] = acc
        B.append(suf)
    # u = s - 1 >= 0:  B u = -B 1
    m = len(B)
    b = [-sum(r) for r in B]
    T = []
    for i in range(m):
        row = [Fraction(v) for v in B[i]] + [Fraction(0)] * m + [Fraction(b[i])]
        if b[i] < 0:
            row = [-v for v in row]
        row[d + i] = Fraction(1)
        T.append(row)
    nv = d + m
    basis = [d + i for i in range(m)]
    # objective: minimize sum of artificials -> reduced costs
    def obj_row():
        c = [Fraction(0)] * (nv + 1)
        for i in range(m):
            c[d + i] += 1
        for i in range(m):
            if basis[i] >= d:
                for j in range(nv + 1):
                    c[j] -= T[i][j]
        return c
    while True:
        c = obj_row()
        ent = next((j for j in range(nv) if c[j] < 0), None)  # Bland
        if ent is None:
            break
        best = None
        for i in range(m):
            if T[i][ent] > 0:
                ratio = T[i][nv] / T[i][ent]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:
            return None  # unbounded (cannot happen in phase 1)
        i = best[1]
        pv = T[i][ent]
        T[i] = [v / pv for v in T[i]]
        for k in range(m):
            if k != i and T[k][ent] != 0:
                f = T[k][ent]
                T[k] = [a - f * bb for a, bb in zip(T[k], T[i])]
        basis[i] = ent
    val = sum(T[i][nv] for i in range(m) if basis[i] >= d)
    if val != 0:
        return None
    u = [Fraction(0)] * d
    for i in range(m):
        if basis[i] < d:
            u[basis[i]] = T[i][nv]
    x, acc = [], Fraction(0)
    for j in range(d):
        acc += 1 + u[j]
        x.append(acc)
    # sanity
    for a in rows:
        assert sum(Fraction(ai) * xi for ai, xi in zip(a, x)) == 0
    return x

# ---------------------------------------------------------------- per-m context
class Ctx:
    def __init__(self, m):
        self.m = m
        self.d = len(m)
        self.Wc = tuple(c for c in range(self.d) for _ in range(m[c]))
        self.n = len(self.Wc)
        self.k = self.n - 4
        self.parts = color_partitions(self.Wc, self.k)
        rng = [range(-mj, mj + 1) for mj in m]
        V = []
        for v in itertools.product(*rng):
            nz = next((a for a in v if a != 0), 0)
            if nz > 0:
                V.append(v)
        self.V = np.array(V, dtype=np.int64) if V else np.zeros((0, self.d), dtype=np.int64)
        self.lpcache = {}

    def feasible(self, S):
        key = S.key()
        if key not in self.lpcache:
            self.lpcache[key] = lp_feasible([list(r) for r in key], self.d)
        return self.lpcache[key]

    def witness(self, S):
        p = self.feasible(S)
        assert p is not None
        den = 1
        for a in p:
            den = den * a.denominator // gcd(den, a.denominator)
        p = [int(a * den) for a in p]
        basis = S.kernel_basis(self.d)
        for attempt in range(200):
            R = 50 * (attempt + 1)
            coef = [random.randint(-R, R) for _ in basis]
            pert = [sum(c * b[j] for c, b in zip(coef, basis)) for j in range(self.d)]
            K = 2 * sum(abs(t) for t in pert) + 1
            x = [K * pj + qj for pj, qj in zip(p, pert)]
            g = 0
            for t in x:
                g = gcd(g, t)
            x = [t // g for t in x]
            assert all(sum(r[j] * x[j] for j in range(self.d)) == 0 for r in S.rows.values())
            if not (x[0] > 0 and all(x[j] < x[j + 1] for j in range(self.d - 1))):
                continue
            if self.generic(S, x):
                return x
        raise RuntimeError("no generic witness")

    def generic(self, S, x):
        if len(self.V) == 0:
            return True
        z = self.V[(self.V @ np.array(x, dtype=np.int64)) == 0]
        return all(S.contains([int(a) for a in v]) for v in z)

# ---------------------------------------------------------------- brute-force type
def ssum(g, x):
    return sum(x[c] for c in g)

def type_at(ctx, x, E, full_check=True):
    """Return (tau, info) for the pair (W, sums(E)) at integer values x, or None if not sum-free."""
    y = sorted(ssum(C, x) for C in E)
    R = [H for H in ctx.parts if sorted(ssum(C, x) for C in H) == y]
    assert E in R
    vals = set(x)
    # sum-free
    for H in R:
        for C in H:
            for r in range(2, len(C) + 1):
                for g in itertools.combinations(C, r):
                    if ssum(g, x) in vals:
                        return None
    # reduced: no partition of W with a singleton class realizes y (implied by sum-free; check)
    # families of D
    Dset = set()
    for H in R:
        for choice in itertools.product(*[class_options(C) for C in H]):
            fam = tuple(sorted(g for part in choice for g in part))
            Dset.add(fam)
    fib = {}
    for f in Dset:
        content = tuple(sorted(c for g in f for c in g))
        sums = tuple(sorted(ssum(g, x) for g in f))
        fib.setdefault((content, sums), []).append(f)
    F3 = []
    info = {"maxfib": {}}
    for key, fs in fib.items():
        rk = sum(len(g) - 1 for g in fs[0])
        info["maxfib"][rk] = max(info["maxfib"].get(rk, 0), len(fs))
        if len(fs) > 1:
            if rk <= 2:
                raise AssertionError(("Lemma1 rank<=2 fails", ctx.m, x, E, fs))
            if rk == 3:
                if len(fs) > 2:
                    raise AssertionError(("Lemma1 rank3 >2", ctx.m, x, E, fs))
                shapes = {tuple(sorted(len(g) for g in f)) for f in fs}
                if not shapes <= {(2, 3), (2, 2, 2)} or len(shapes) != 1:
                    raise AssertionError(("Lemma1 rank3 shape", ctx.m, x, E, fs))
                F3.append(tuple(sorted(fs)))
            elif rk == 4:
                if sorted(fs) != sorted(R):
                    raise AssertionError(("rank4 fiber != R", ctx.m, x, E, fs, R))
            else:
                raise AssertionError("rank>4")
    rank4 = [f for f in Dset if sum(len(g) - 1 for g in f) == 4]
    assert sorted(rank4) == sorted(R)
    tau = (ctx.m, tuple(R), tuple(sorted(F3)))
    vi = (len(R) == 1 and not F3)
    return tau, {"R": R, "D": Dset, "fib": fib, "vi": vi, "y": y}

# ---------------------------------------------------------------- DFS
def sign_infeasible(v):
    """v.x = 0 impossible on 0<x1<...<xd if all suffix sums have one sign (not all 0)."""
    acc, pos, neg = 0, False, False
    for a in reversed(v):
        acc += a
        if acc > 0:
            pos = True
        elif acc < 0:
            neg = True
    return (pos and not neg) or (neg and not pos)

def diffvec(A, B, d):
    a, b = cvec(A, d), cvec(B, d)
    return [p - q for p, q in zip(a, b)]

def children(ctx, S, E, info):
    d = ctx.d
    R = set(info["R"])
    seen = set()
    out = []
    def try_eqs(eqs):
        vs = []
        for v in eqs:
            if all(a == 0 for a in v):
                continue
            if sign_infeasible(v):
                return
            vs.append(tuple(v))
        key0 = frozenset(tuple(prim(list(v))) for v in vs)
        if key0 in seen:
            return
        seen.add(key0)
        S2 = S.copy()
        grew = False
        for v in vs:
            if S2.add(v):
                grew = True
        if not grew:
            return
        out.append(S2)
    # (a) new realizations
    for H in ctx.parts:
        if H in R:
            continue
        for perm in set(itertools.permutations(H)):
            try_eqs([diffvec(E[i], perm[i], d) for i in range(len(E))])
    # (b) new rank-3 equivalences
    fams3 = {}
    for (content, sums), fs in info["fib"].items():
        rk = sum(len(g) - 1 for g in fs[0])
        if rk == 3:
            fams3.setdefault(content, []).append(fs)
    for content, fibers in fams3.items():
        for i in range(len(fibers)):
            for j in range(i + 1, len(fibers)):
                for f in fibers[i]:
                    for g in fibers[j]:
                        if len(f) != len(g) or len(f) == 1:
                            continue
                        for perm in set(itertools.permutations(g)):
                            try_eqs([diffvec(f[t], perm[t], d) for t in range(len(f))])
    return out

def run_m(ctx, results, stats):
    for E in ctx.parts:
        start = Space()
        stack = [start]
        visited = {start.key()}
        while stack:
            S = stack.pop()
            stats["nodes"] += 1
            x = ctx.witness(S)
            r = type_at(ctx, x, E)
            if r is None:
                stats["sumfree_pruned"] += 1
                continue
            tau, info = r
            if tau not in results:
                results[tau] = {"x": x, "y": info["y"], "vi": info["vi"]}
            for S2 in children(ctx, S, E, info):
                k2 = S2.key()
                if k2 in visited:
                    continue
                visited.add(k2)
                if ctx.feasible(S2) is None:
                    stats["lp_infeasible"] += 1
                    continue
                stack.append(S2)

def main():
    n = int(sys.argv[1])
    outfile = sys.argv[2]
    t0 = time.time()
    results = {}
    stats = {"nodes": 0, "sumfree_pruned": 0, "lp_infeasible": 0}
    for m in compositions(n):
        ctx = Ctx(m)
        if not ctx.parts:
            continue
        before = len(results)
        run_m(ctx, results, stats)
        print("m", m, "parts", len(ctx.parts), "types", len(results) - before,
              "nodes", stats["nodes"], "t=%.1f" % (time.time() - t0), flush=True)
    out = []
    for tau, w in results.items():
        m, R, F3 = tau
        out.append({"m": list(m), "R": [[list(c) for c in H] for H in R],
                    "F3": [[[list(g) for g in f] for f in fib] for fib in F3],
                    "x": w["x"], "y": w["y"], "vi": w["vi"]})
    out.sort(key=lambda o: (o["m"], o["R"], o["F3"]))
    with open(outfile, "w") as fh:
        json.dump({"n": n, "types": out, "stats": stats, "seconds": time.time() - t0}, fh)
    nvi = sum(1 for o in out if not o["vi"])
    print("N", n, "TYPES", len(out), "NONVI", nvi, "STATS", stats, "sec %.1f" % (time.time() - t0))

if __name__ == "__main__":
    main()
