#!/usr/bin/env python3
"""Standalone exact verifier for the paper "Rank numbers of multiset-partition posets".

Usage:  python3 verify/verify.py <check> [--full]

Every check prints one JSON object on standard output and exits with status 0 on
success and 1 on failure.  Only the Python standard library is used.  All arithmetic
is exact: Python integers, and fractions.Fraction where rational numbers occur.
Nothing here imports the programs of the source reports.

Notation (as in the paper).  A shape is a nonincreasing tuple of positive integers
lam = (lam_1, ..., lam_d); W_k(lam) is the number of multiset partitions of lam
(multisets of nonzero vectors in N^d with sum lam) having exactly k blocks.
"""
import sys, json, time, hashlib, itertools, re
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

try:
    import resource
except ImportError:          # not available on every platform
    resource = None

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates'
FULL = '--full' in sys.argv[1:]


# ----------------------------------------------------------------------------------
# 1. Integer partitions, cycle types, and elementary sequence tests
# ----------------------------------------------------------------------------------

def partitions(n, maxpart=None):
    """All partitions of n as nonincreasing tuples."""
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def partitions_min2(n, maxpart=None):
    """Partitions of n with every part at least 2 (the 'cores')."""
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 1, -1):
        for rest in partitions_min2(n - p, p):
            yield (p,) + rest


def z_of(mu):
    """z_mu = prod_r r^{m_r} m_r!, the centralizer order of cycle type mu."""
    z = 1
    for r, m in Counter(mu).items():
        z *= r ** m * factorial(m)
    return z


def f_table(mu, A):
    """[x^a] prod_{r in mu} 1/(1-x^r) for a = 0..A."""
    c = [1] + [0] * A
    for r in mu:
        for a in range(r, A + 1):
            c[a] += c[a - r]
    return c


def lc_failures(row, lo=None, hi=None):
    """Positions k with row[k]^2 < row[k-1]*row[k+1] (row indexed from 0)."""
    n = len(row)
    out = []
    for k in range(1, n - 1):
        if row[k] * row[k] < row[k - 1] * row[k + 1]:
            out.append(k)
    return out


def is_unimodal(seq):
    """Weak unimodality of a finite sequence."""
    i, n = 0, len(seq)
    while i + 1 < n and seq[i] <= seq[i + 1]:
        i += 1
    while i + 1 < n and seq[i] >= seq[i + 1]:
        i += 1
    return i == n - 1


def has_interval_support(seq):
    pos = [i for i, v in enumerate(seq) if v != 0]
    return not pos or all(seq[i] != 0 for i in range(pos[0], pos[-1] + 1))


# ----------------------------------------------------------------------------------
# 2. Rank rows.  Three independent methods.
# ----------------------------------------------------------------------------------

class ShapeTree:
    """All nonempty shapes of mass <= N, with rank rows from slot-Burnside counting.

    H_q(lam) = sum_{mu |- q} z_mu^{-1} prod_i f_mu(lam_i) counts multiset partitions of
    lam with at most q blocks (Burnside on q unlabelled, possibly empty slots), and
    W_q = H_q - H_{q-1}.  Shapes are arranged in a tree (a shape's parent drops its last
    part), so each product over the parts is one multiplication per shape.
    """

    def __init__(self, N):
        self.N = N
        shapes, parent, last, mass = [()], [-1], [0], [0]

        def rec(idx, rem, maxp):
            for p in range(1, min(rem, maxp) + 1):
                shapes.append(shapes[idx] + (p,))
                parent.append(idx)
                last.append(p)
                mass.append(mass[idx] + p)
                rec(len(shapes) - 1, rem - p, p)

        rec(0, N, N)
        S = len(shapes)
        acc = [[0] * (mass[i] + 1) for i in range(S)]
        for q in range(1, N + 1):
            fq = factorial(q)
            for mu in partitions(q):
                cls = fq // z_of(mu)
                f = f_table(mu, N)
                prod = [1] * S
                for i in range(1, S):
                    v = prod[parent[i]] * f[last[i]]
                    prod[i] = v
                    if mass[i] >= q:
                        acc[i][q] += cls * v
        self.rows = {(): [1]}
        for i in range(1, S):
            n = mass[i]
            H = [0] * (n + 1)
            for q in range(1, n + 1):
                fq = factorial(q)
                assert acc[i][q] % fq == 0
                H[q] = acc[i][q] // fq
            self.rows[shapes[i]] = [0] + [H[q] - H[q - 1] for q in range(1, n + 1)]


def burnside_H(shape, q):
    """H_q(shape) for one shape, exactly."""
    if q <= 0:
        return 1 if not shape else 0
    tot = 0
    fq = factorial(q)
    A = max(shape) if shape else 0
    for mu in partitions(q):
        f = f_table(mu, A)
        p = fq // z_of(mu)
        for a in shape:
            p *= f[a]
        tot += p
    assert tot % fq == 0
    return tot // fq


def burnside_W(shape, q):
    return burnside_H(shape, q) - burnside_H(shape, q - 1)


def brute_partitions(shape, min_block=1):
    """Enumerate all multiset partitions of the vector `shape` directly.

    Blocks are listed in nonincreasing lexicographic order, so each multiset of
    blocks is produced exactly once.  Yields tuples of blocks.
    """
    d = len(shape)
    vecs = [v for v in itertools.product(*[range(a + 1) for a in shape])
            if sum(v) >= min_block]
    vecs.sort(reverse=True)

    def rec(rem, start, acc):
        if not any(rem):
            yield tuple(acc)
            return
        for idx in range(start, len(vecs)):
            v = vecs[idx]
            if all(v[i] <= rem[i] for i in range(d)):
                acc.append(v)
                yield from rec(tuple(rem[i] - v[i] for i in range(d)), idx, acc)
                acc.pop()

    yield from rec(tuple(shape), 0, [])


def brute_row(shape):
    n = sum(shape)
    row = [0] * (n + 1)
    for p in brute_partitions(shape):
        row[len(p)] += 1
    if not shape:
        row = [1]
    return row


def euler_row(shape):
    """Coefficient of x^shape in prod_{v != 0} 1/(1 - t x^v), by a box knapsack."""
    n = sum(shape)
    box = list(itertools.product(*[range(a + 1) for a in shape]))
    dp = {u: [0] * (n + 1) for u in box}
    dp[tuple(0 for _ in shape)][0] = 1
    for v in box:
        if not any(v):
            continue
        for u in box:                       # lexicographic order: u - v precedes u
            if all(u[i] >= v[i] for i in range(len(u))):
                src = dp[tuple(u[i] - v[i] for i in range(len(u)))]
                tgt = dp[u]
                for k in range(n):
                    if src[k]:
                        tgt[k + 1] += src[k]
    return dp[tuple(shape)]


def pnk_table(N):
    """p[n][k] = number of partitions of n into exactly k parts, n <= N."""
    p = [[1]] + [[0] * (n + 1) for n in range(1, N + 1)]
    for n in range(1, N + 1):
        row = p[n]
        for k in range(1, n + 1):
            v = p[n - 1][k - 1] if k - 1 <= n - 1 else 0
            if n - k >= k:
                v += p[n - k][k]
            row[k] = v
    return p


def stirling2_rows(J):
    S = [[1]]
    for j in range(1, J + 1):
        prev = S[-1] + [0]
        S.append([0] + [r * prev[r] + prev[r - 1] for r in range(1, j + 1)])
    return S


# ----------------------------------------------------------------------------------
# 3. The kernel K_beta(k, r) and the condition (WY)
# ----------------------------------------------------------------------------------

def compositions(g, parts):
    if parts == 1:
        yield (g,)
        return
    for first in range(g, -1, -1):
        for rest in compositions(g - first, parts - 1):
            yield (first,) + rest


def kernel_combos(beta):
    """Group the sub-vectors alpha <= beta (coordinatewise, labelled colours).

    Returns a list of (weight, alpha_shape, dcounts, kappa):
      weight  = number of labelled alpha in the class,
      alpha   = sorted nonzero entries of alpha (a shape),
      dcounts = multiset of d_j = beta_j - alpha_j, as a dict d -> multiplicity,
      kappa   = prod_j beta_j! / d_j!  (integer).
    """
    groups = sorted(Counter(beta).items())
    per = []
    for v, g in groups:
        opts = []
        for comp in compositions(g, v + 1):      # comp[val] = number of colours with alpha=val
            w = factorial(g)
            for c in comp:
                w //= factorial(c)
            opts.append((w, v, comp))
        per.append(opts)
    out = []
    for choice in itertools.product(*per):
        weight, alpha, dcounts, kappa = 1, [], Counter(), 1
        for w, v, comp in choice:
            weight *= w
            for val, cnt in enumerate(comp):
                if cnt:
                    alpha += [val] * cnt if val else []
                    dcounts[v - val] += cnt
                    kappa *= (factorial(v) // factorial(v - val)) ** cnt
        out.append((weight, tuple(sorted(alpha, reverse=True)), dict(dcounts), kappa))
    return out


class Kernel:
    """K_beta(k, r) = sum_{alpha <= beta} W_{k-r}(alpha) prod_j C(beta_j - alpha_j + r - 1, beta_j - alpha_j)
    for r >= 1, and K_beta(k, 0) = W_k(beta) (used only when the index 0 is adjoined)."""

    def __init__(self, beta, rowfn):
        self.beta = tuple(beta)
        self.b = sum(beta)
        self.combos = kernel_combos(self.beta)
        self.rowfn = rowfn
        self.cache = {}

    def W(self, alpha, i):
        row = self.rowfn(alpha)
        return row[i] if 0 <= i < len(row) else 0

    def __call__(self, k, r):
        key = (k, r)
        if key in self.cache:
            return self.cache[key]
        if r == 0:
            v = self.W(self.beta, k)
        elif r < 0:
            v = 0
        else:
            i = k - r
            v = 0
            if 0 <= i <= self.b:
                for weight, alpha, dc, kappa in self.combos:
                    w = self.W(alpha, i)
                    if w:
                        t = weight * w
                        for d, cnt in dc.items():
                            t *= comb(d + r - 1, d) ** cnt
                        v += t
        self.cache[key] = v
        return v


def wy_integer(K, k, rmin=1):
    """Check (WY) at one k with the index set {r >= rmin}.

    C_k(r,s) as in the paper; for each m the sums of C_k(r, m-r) over r from the
    centre r = floor(m/2) downwards must stay nonnegative.  Returns None or the
    first failing (m, r)."""
    b = K.b
    lo = max(rmin, k - b - 1)
    rs = range(lo, k + 2)
    groups = {}
    for r in rs:
        for s in rs:
            if r > s:
                continue
            if r == s:
                c = K(k, r) ** 2 - K(k - 1, r) * K(k + 1, r)
            else:
                c = (2 * K(k, r) * K(k, s) - K(k - 1, r) * K(k + 1, s)
                     - K(k - 1, s) * K(k + 1, r))
            groups.setdefault(r + s, []).append((r, c))
    for m, lst in groups.items():
        tot = 0
        for r, c in sorted(lst, key=lambda t: -t[0]):
            tot += c
            if tot < 0:
                return (m, r)
    return None


def rising_polys(cmax, dmax):
    """R[c][d] = coefficient list (in h) of (h+c)(h+c+1)...(h+c+d-1)."""
    R = {}
    for c in range(1, cmax + 1):
        row = [[1]]
        for d in range(1, dmax + 1):
            p = row[-1]
            s = c + d - 1
            q = [0] * (len(p) + 1)
            for e, a in enumerate(p):
                q[e] += s * a
                q[e + 1] += a
            row.append(q)
        R[c] = row
    return R


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_eval(p, h):
    v = 0
    for c in reversed(p):
        v = v * h + c
    return v


def wy_certificate(beta, rowfn, selftest=False):
    """Certify (WY) for K_beta at every integer k >= 2.

    (a) For 2 <= k <= b+4 the condition is checked on exact integers.
    (b) For k >= b+2 every C_k(r,s) and every centre-outward prefix is a fixed
        polynomial in h = k - b - 2 (Section 5 of the paper); we build L*Q_i from the
        defining formula (L = prod beta_j!), never by interpolation, and require all
        coefficients of every prefix to be >= 0.  This proves the prefix >= 0 for every
        integer h >= 0.
    Products are formed by Kronecker substitution (packing a polynomial with
    nonnegative integer coefficients into one integer with slots of W bytes); the slot
    width is chosen from an explicit bound so that no slot can overflow, positive and
    negative parts are accumulated separately, and the slots are compared one by one.
    Returns a dict with the outcome and the number of nonzero prefix polynomials.
    """
    beta = tuple(sorted(beta, reverse=True))
    b = sum(beta)
    K = Kernel(beta, rowfn)
    for k in range(2, b + 5):
        bad = wy_integer(K, k)
        if bad is not None:
            return {'beta': list(beta), 'ok': False, 'where': 'integer', 'k': k, 'at': bad}
    L = 1
    for x in beta:
        L *= factorial(x)
    dmax = max(beta)
    R = rising_polys(b + 3, dmax)
    combos = K.combos
    # base polynomials kappa*weight*prod_j R[c][d_j], for every combo and shift c
    Kp = {}
    for o in range(-1, b + 2):
        c = b + 2 - o
        bases = []
        for weight, alpha, dc, kappa in combos:
            p = [kappa * weight]
            for d, cnt in dc.items():
                for _ in range(cnt):
                    p = poly_mul(p, R[c][d])
            bases.append(p)
        for e in (-1, 0, 1):
            i = e + o
            if not 0 <= i <= b:
                Kp[(e, o)] = None
                continue
            acc = [0] * (b + 1)
            for (weight, alpha, dc, kappa), p in zip(combos, bases):
                w = K.W(alpha, i)
                if w:
                    for j, a in enumerate(p):
                        acc[j] += w * a
            while len(acc) > 1 and acc[-1] == 0:
                acc.pop()
            Kp[(e, o)] = acc
    # the polynomials must agree with the integers: L*K(k+e, k-o) at k = b+2+h
    for (e, o), p in Kp.items():
        for h in (0, 1, 2):
            k = b + 2 + h
            want = L * K(k + e, k - o)
            got = poly_eval(p, h) if p is not None else 0
            if want != got:
                return {'beta': list(beta), 'ok': False, 'where': 'poly/integer mismatch'}
    kmax = max(max(p) for p in Kp.values() if p is not None)
    bound = 2 * (b + 4) * (b + 1) * kmax * kmax
    W = (bound.bit_length() + 8) // 8 + 1
    nslots = 2 * b + 1

    def pack(p):
        if p is None:
            return 0
        return int.from_bytes(b''.join(c.to_bytes(W, 'big') for c in reversed(p)), 'big')

    P0 = {o: pack(Kp[(0, o)]) for o in range(-1, b + 2)}
    Pm = {o: pack(Kp[(-1, o)]) for o in range(-1, b + 2)}
    Pp = {o: pack(Kp[(1, o)]) for o in range(-1, b + 2)}
    width = nslots * W
    npoly = 0
    for sigma in range(-2, 2 * b + 3):
        pos = neg = 0
        lpos, lneg = [], []
        for i in range((sigma + 1) // 2, min(b + 1, sigma + 1) + 1):
            j = sigma - i
            if j < -1 or j > i:
                continue
            if i == j:
                pos += P0[i] * P0[j]
                neg += Pm[i] * Pp[j]
            else:
                pos += 2 * P0[i] * P0[j]
                neg += Pm[i] * Pp[j] + Pm[j] * Pp[i]
            if selftest:
                lpos.append((i, j))
            if pos != neg:
                npoly += 1
                pb = pos.to_bytes(width, 'big')
                nb = neg.to_bytes(width, 'big')
                if any(pb[s:s + W] < nb[s:s + W] for s in range(0, width, W)):
                    return {'beta': list(beta), 'ok': False, 'where': 'polynomial',
                            'sigma': sigma, 'i': i}
                if selftest:
                    # recompute this prefix with plain coefficient lists
                    tot = [0] * nslots
                    for (ii, jj) in lpos:
                        terms = [((2 if ii != jj else 1), Kp[(0, ii)], Kp[(0, jj)]),
                                 (-1, Kp[(-1, ii)], Kp[(1, jj)])]
                        if ii != jj:
                            terms.append((-1, Kp[(-1, jj)], Kp[(1, ii)]))
                        for sgn, x, y in terms:
                            if x is None or y is None:
                                continue
                            for u, cu in enumerate(poly_mul(x, y)):
                                tot[u] += sgn * cu
                    unpacked = [int.from_bytes(pb[width - (u + 1) * W: width - u * W], 'big')
                                - int.from_bytes(nb[width - (u + 1) * W: width - u * W], 'big')
                                for u in range(nslots)]
                    if unpacked != tot:
                        return {'beta': list(beta), 'ok': False, 'where': 'selftest'}
    return {'beta': list(beta), 'ok': True, 'npoly': npoly}


# ----------------------------------------------------------------------------------
# 4. Top positions: the binomial-basis coefficients M_m(c)
# ----------------------------------------------------------------------------------

def simplex(T, L):
    """All e in N^T with |e| <= L."""
    def rec(t, rem):
        if t == T:
            yield ()
            return
        for x in range(rem + 1):
            for rest in rec(t + 1, rem - x):
                yield (x,) + rest
    return list(rec(0, L))


def axis_transform(vals, points, T, inverse=False):
    """F(e) = sum_{c <= e} prod_v C(e_v, c_v) N(c), one axis at a time (inverse: signs)."""
    cur = dict(vals)
    for v in range(T):
        new = {}
        for e in points:
            ev = e[v]
            s = 0
            for c in range(ev + 1):
                x = cur.get(e[:v] + (c,) + e[v + 1:], 0)
                if x:
                    t = comb(ev, c) * x
                    s += -t if (inverse and (ev - c) % 2) else t
            if s:
                new[e] = s
        cur = new
    return cur


def g_counts(maxmass):
    """g[gamma][j] = number of multiset partitions of gamma into blocks of size >= 2
    with excess |gamma| - (number of blocks) = j, for every shape gamma of mass <= maxmass."""
    g = {(): {0: 1}}
    for n in range(1, maxmass + 1):
        for gam in partitions(n):
            cnt = Counter()
            for p in brute_partitions(gam, min_block=2):
                cnt[n - len(p)] += 1
            g[gam] = dict(cnt)
    return g


def top_N(j, T, g):
    """N_j(c) for every class vector c with |c| <= 2j (labelled colours, all used)."""
    out = {}
    for c in simplex(T, 2 * j):
        caps = [v + 1 for v in range(T) for _ in range(c[v])]
        s = len(caps)
        tot = 0

        def rec(idx, budget, gam):
            nonlocal tot
            if idx == s:
                key = tuple(sorted(gam, reverse=True))
                tot += g.get(key, {}).get(j, 0)
                return
            for x in range(1, min(caps[idx], budget) + 1):
                gam.append(x)
                rec(idx + 1, budget - x, gam)
                gam.pop()

        rec(0, 2 * j, [])
        if tot:
            out[c] = tot
    return out


def top_coefficients(m, g):
    T = 2 * m + 2
    Lmax = 4 * m
    pts = simplex(T, Lmax)
    F = {}
    for j in (m - 1, m, m + 1):
        if j == 0:
            Nj = {tuple([0] * T): 1}
        else:
            Nj = top_N(j, T, g)
        F[j] = axis_transform(Nj, pts, T)
    delta = {e: F[m].get(e, 0) ** 2 - F[m + 1].get(e, 0) * F[m - 1].get(e, 0) for e in pts}
    M = axis_transform(delta, pts, T, inverse=True)
    return M, F, T


def canonical_hash(M):
    items = sorted([list(c), v] for c, v in M.items() if v != 0)
    s = json.dumps(items, separators=(',', ':'))
    return hashlib.sha256(s.encode()).hexdigest()


# ----------------------------------------------------------------------------------
# 5. Bottom positions: the type engine (exact rationals)
# ----------------------------------------------------------------------------------

class BottomEngine:
    """Sufficient condition for W_k^2 >= W_{k-1} W_{k+1}, uniformly over coordinates.

    With m_q(a) = C(a+q-1, q-1), M_q = prod_i m_q(a_i), b_mu = f_mu / m_q:
      W_q/M_q <= 1/q! + sum_{mu |- q, mu != 1^q} z_mu^{-1} prod_i b_mu(a_i)         (U_q)
      W_k/M_k >= 1/k! - sum_{mu |- k-1} z_mu^{-1} prod_i f_mu(a_i)/m_k(a_i)          (L_k)
      W_k^2 - W_{k-1}W_{k+1} = M_k^2 [ (W_k/M_k)^2 - P (W_{k-1}/M_{k-1})(W_{k+1}/M_{k+1}) ],
      P = prod_i rho_k(a_i),  rho_k(a) = (k-1)(a+k) / (k(a+k-1))  (decreasing in a).
    Majorant: f_mu(a)/m_q(a) <= prod_{j=l(mu)}^{q-1} j/(a+j) for l(mu) < q (decreasing).
    A coordinate is either exact (a) or a lower bound (>= M).  For the latter, each
    ratio f_mu(a)/m_q(a) is replaced by the MAJORANT above evaluated at M, and
    rho_k(a) by rho_k(M); both are upper bounds for every a >= M.  (The exact ratio
    at a = M would NOT do: f_mu/m_q is not monotone in a, e.g. mu = (2), q = 2 gives
    [a even]/(a+1) = 1/3, 0, 1/5 at a = 2, 3, 4.)  Sufficient condition:
    L_k > 0 and L_k^2 >= P U_{k-1} U_{k+1}.
    """

    def __init__(self, k, A0=60):
        self.k = k
        self.A0 = A0
        self.parts = {q: list(partitions(q)) for q in range(1, k + 2)}
        self.z = {mu: z_of(mu) for q in self.parts for mu in self.parts[q]}
        self.fcache = {}
        self.cache = {}

    def f(self, mu, a):
        t = self.fcache.get(mu)
        if t is None or len(t) <= a:
            t = f_table(mu, max(2 * a, 64))
            self.fcache[mu] = t
        return t[a]

    @staticmethod
    def m(q, a):
        return comb(a + q - 1, q - 1)

    @staticmethod
    def maj(l, q, M):
        v = Fraction(1)
        for j in range(l, q):
            v *= Fraction(j, M + j)
        return v

    def factor(self, kind, mu, q, tok):
        key = (kind, mu, q, tok)
        v = self.cache.get(key)
        if v is None:
            val, exact = tok
            if kind == 'rho':
                k = self.k
                v = Fraction((k - 1) * (val + k), k * (val + k - 1))
            elif exact:
                v = Fraction(self.f(mu, val), self.m(q, val))
            else:
                v = self.maj(len(mu), q, val)
            self.cache[key] = v
        return v

    def holds(self, toks):
        """toks: Counter of (value, exact) -> multiplicity."""
        k = self.k
        U = {}
        for q in (k - 1, k + 1):
            s = Fraction(1, factorial(q))
            for mu in self.parts[q]:
                if mu == (1,) * q:
                    continue
                t = Fraction(1, self.z[mu])
                for tok, mult in toks.items():
                    t *= self.factor('up', mu, q, tok) ** mult
                s += t
            U[q] = s
        Lk = Fraction(1, factorial(k))
        for mu in self.parts[k - 1]:
            t = Fraction(1, self.z[mu])
            for tok, mult in toks.items():
                t *= self.factor('lo', mu, k, tok) ** mult
            Lk -= t
        P = Fraction(1)
        for tok, mult in toks.items():
            P *= self.factor('rho', None, None, tok) ** mult
        return Lk > 0 and Lk * Lk >= P * U[k - 1] * U[k + 1]

    def uniform_threshold(self, dcap=400):
        """Smallest d such that the bound holds for every shape with >= d coordinates."""
        k, A0 = self.k, self.A0
        supU = {}
        for q in (k - 1, k + 1):
            for mu in self.parts[q]:
                if mu == (1,) * q:
                    continue
                s = max([Fraction(self.f(mu, a), self.m(q, a)) for a in range(1, A0)]
                        + [self.maj(len(mu), q, A0)])
                assert s < 1
                supU[(mu, q)] = s
        supL = {}
        for mu in self.parts[k - 1]:
            s = max([Fraction(self.f(mu, a), self.m(k, a)) for a in range(1, A0)]
                    + [self.maj(len(mu), k, A0)])
            assert s < 1
            supL[mu] = s
        rho1 = Fraction((k - 1) * (k + 1), k * k)
        for d in range(1, dcap + 1):
            U = {q: Fraction(1, factorial(q)) + sum(Fraction(1, self.z[mu]) * s ** d
                                                     for (mu, qq), s in supU.items() if qq == q)
                 for q in (k - 1, k + 1)}
            Lk = Fraction(1, factorial(k)) - sum(Fraction(1, self.z[mu]) * s ** d
                                                 for mu, s in supL.items())
            if Lk > 0 and Lk * Lk >= rho1 ** d * U[k - 1] * U[k + 1]:
                return d
        raise RuntimeError('no uniform threshold below cap')

    def exact_check(self, shape):
        k = self.k
        H = {q: burnside_H(shape, q) for q in range(k - 2, k + 2)}
        W = {q: H[q] - H[q - 1] for q in range(k - 1, k + 2)}
        return W[k] * W[k] >= W[k - 1] * W[k + 1]

    def run(self):
        d0 = self.uniform_threshold()
        ntypes = 0
        direct = 0
        failing = []
        for d in range(1, d0):
            start = ((), (1,) * d)
            stack = [start]
            seen = {start}
            while stack:
                ex, inex = stack.pop()
                ntypes += 1
                toks = Counter([(a, True) for a in ex] + [(M, False) for M in inex])
                if self.holds(toks):
                    continue
                if not inex:
                    direct += 1
                    if not self.exact_check(tuple(sorted(ex, reverse=True))):
                        failing.append(tuple(sorted(ex, reverse=True)))
                    continue
                M = inex[0]                     # smallest lower bound (inex is sorted)
                rest = inex[1:]
                t1 = (tuple(sorted(ex + (M,))), rest)
                t2 = (ex, tuple(sorted(rest + (M + 1,))))
                for t in (t1, t2):
                    if t not in seen:
                        seen.add(t)
                        stack.append(t)
        return {'k': self.k, 'uniform_d': d0, 'types': ntypes, 'direct_shapes': direct,
                'failing': sorted([list(s) for s in failing])}


# ----------------------------------------------------------------------------------
# 6. Two colours: exact rows by a packed Euler-product knapsack
# ----------------------------------------------------------------------------------

def two_colour_rows(A):
    """rows[(a,b)] for 0 <= a, b <= A (polynomials in t packed into integers)."""
    # totals first: an exact upper bound for every coefficient at every stage
    tot = [[0] * (A + 1) for _ in range(A + 1)]
    tot[0][0] = 1
    vecs = [(i, j) for i in range(A + 1) for j in range(A + 1) if i or j]
    for i, j in vecs:
        for a in range(i, A + 1):
            ra, rs = tot[a], tot[a - i]
            for b in range(j, A + 1):
                ra[b] += rs[b - j]
    B = max(max(r) for r in tot).bit_length() + 1
    T = [[0] * (A + 1) for _ in range(A + 1)]
    T[0][0] = 1
    for i, j in vecs:
        for a in range(i, A + 1):
            ra, rs = T[a], T[a - i]
            for b in range(j, A + 1):
                x = rs[b - j]
                if x:
                    ra[b] += x << B
    mask = (1 << B) - 1
    rows = {}
    for a in range(A + 1):
        for b in range(A + 1):
            x = T[a][b]
            row = []
            for _ in range(a + b + 1):
                row.append(x & mask)
                x >>= B
            assert x == 0 and sum(row) == tot[a][b]
            rows[(a, b)] = row
    return rows


# ----------------------------------------------------------------------------------
# 7. Certificates
# ----------------------------------------------------------------------------------

def load(name):
    with open(CERT / name) as fh:
        return json.load(fh)


# ----------------------------------------------------------------------------------
# 8. Checks
# ----------------------------------------------------------------------------------

def expected_lc_failures_onecolour(n, table):
    """Failure positions k for (n) predicted by the defect table (n <= 2000)."""
    out = []
    for entry in table:
        r = entry['defect']
        if any(lo <= n <= hi for lo, hi in entry['n_ranges']):
            out.append(n - r)
    return sorted(out)


def check_rows():
    """All shapes of mass <= N: three row methods agree; identities; failure list."""
    exp = load('expected.json')
    N = 30 if FULL else 22
    t = ShapeTree(N)
    rows = t.rows
    res = {'N': N, 'shapes': len(rows) - 1}
    # (a) independent methods on small shapes
    nb = ne = 0
    for sh in rows:
        if 0 < sum(sh) <= 8:
            assert brute_row(sh) == rows[sh], sh
            nb += 1
        if 0 < sum(sh) <= 10 and len(sh) <= 6:
            assert euler_row(sh) == rows[sh], sh
            ne += 1
    res['brute_force_agree'] = nb
    res['euler_product_agree'] = ne
    # (b) identities
    npen = nw = 0
    for sh, row in rows.items():
        n = sum(sh)
        if n == 0:
            continue
        assert row[n] == 1 and row[1] == 1
        d = len(sh)
        r = sum(1 for a in sh if a >= 2)
        s = sum(1 for a in sh if a >= 3)
        u = sum(1 for a in sh if a >= 4)
        if n >= 3:
            assert row[n - 1] == comb(d, 2) + r
            lhs = row[n - 1] ** 2 - row[n - 2] * row[n]
            rhs = Fraction(d * (d + 1) * (d + 2) * (3 * d - 7), 24) + (d - r) + d * (r - s) + (r - u)
            assert lhs == rhs, sh
            npen += 1
            # W_2 and W_3 by Burnside on two and three slots
            A = B = C = 1
            for a in sh:
                A *= a + 1
                B *= comb(a + 2, 2)
                C *= a // 2 + 1
            E = 1 if all(a % 2 == 0 for a in sh) else 0
            D = 1 if all(a % 3 == 0 for a in sh) else 0
            assert 2 * row[2] == A + E - 2
            assert 6 * row[3] == B + 3 * C + 2 * D - 3 * A - 3 * E
            assert row[2] ** 2 >= row[1] * row[3]
            if d >= 2:
                assert row[2] ** 2 > row[1] * row[3]
            nw += 1
    res['penultimate_formula_checked'] = npen
    res['W2_W3_formulas_checked'] = nw
    # (c) singleton recurrence  W_k(lam,1) = sum_{alpha <= lam} W_{k-1}(alpha)
    nrec = 0
    for sh, row in rows.items():
        if sum(sh) >= min(N, 21) or len(sh) > 6:
            continue
        ext = tuple(sorted(sh + (1,), reverse=True))
        want = [0] * (sum(sh) + 2)
        for alpha in itertools.product(*[range(a + 1) for a in sh]):
            ar = rows[tuple(sorted([x for x in alpha if x], reverse=True))]
            for k, v in enumerate(ar):
                want[k + 1] += v
        assert want == rows[ext], sh
        nrec += 1
    res['singleton_recurrence_checked'] = nrec
    # (d) kernel identity  W_k(beta,1^j) = sum_r S(j,r) K_beta(k,r)
    S2 = stirling2_rows(N)
    nker = 0
    for sh in rows:
        if not sh or sum(sh) > 12:
            continue
        beta = tuple(a for a in sh if a >= 2)
        jmax = N - sum(beta)
        K = Kernel(beta, lambda al: rows[al])
        for j in range(1, min(jmax, 12 - sum(beta)) + 1):
            lam = beta + (1,) * j
            n = sum(lam)
            want = [sum(S2[j][r] * K(k, r) for r in range(1, j + 1)) for k in range(n + 1)]
            assert want == rows[lam], (beta, j)
            nker += 1
    res['kernel_identity_checked'] = nker
    # (e) LC failures and unimodality
    table = exp['onecolour_defects']
    n_fail_shapes = n_fail_pos = 0
    by_colours = Counter()
    for sh, row in rows.items():
        if not sh:
            continue
        assert is_unimodal(row[1:]), sh
        f = lc_failures(row)
        d = len(sh)
        if d == 1:
            assert f == expected_lc_failures_onecolour(sh[0], table), sh
        elif d == 2:
            a, b = sh
            assert f == ([a + b - 1] if b >= 4 else []), sh
        else:
            assert f == [], sh
        if f:
            n_fail_shapes += 1
            n_fail_pos += len(f)
            by_colours[min(d, 3)] += 1
    res['lc_failing_shapes'] = n_fail_shapes
    res['lc_failed_positions'] = n_fail_pos
    res['lc_failing_by_colours'] = {str(k): v for k, v in sorted(by_colours.items())}
    res['unimodality_failures'] = 0
    # (f) Theorems A and B and the corollary of Section 5, directly on these rows
    for sh, row in rows.items():
        n = sum(sh)
        if n >= 4:
            assert row[n - 2] ** 2 >= row[n - 1] * row[n - 3]
        if n >= 5:
            ok = row[n - 3] ** 2 >= row[n - 2] * row[n - 4]
            assert ok == (len(sh) >= 2 or n <= 7), sh
        for k in (3, 4, 5, 6):
            if k + 1 <= n:
                ok = row[k] ** 2 >= row[k - 1] * row[k + 1]
                assert ok == (tuple(sh) not in {tuple(x) for x in exp['bottom_exceptions'][str(k)]}), (sh, k)
    for key, want in exp['sample_rows'].items():
        assert rows[tuple(json.loads(key))] == want, key
    return res


def check_onecolour():
    """p(n,k), n <= 2000: complete list of failed log-concavity positions; also the
    finite part of the partition-function statement used in Section 8."""
    exp = load('expected.json')
    N = 2000
    p = pnk_table(N)
    table = exp['onecolour_defects']
    nfail = 0
    outside = []   # failures outside the upper half n >= 2r + 2 (Theorem 8.1(b) remark)
    for n in range(1, N + 1):
        row = p[n]
        f = lc_failures(row)
        assert f == expected_lc_failures_onecolour(n, table), n
        assert is_unimodal(row[1:]), n
        nfail += len(f)
        outside += [(n, k) for k in f if n < 2 * (n - k) + 2]
    assert len(outside) == 30 and max(n for n, _ in outside) == 51, outside
    # p(r) = p(2r, r): partition function, and its log-concavity defects for r <= 1000
    pf = [p[2 * r][r] if r else 1 for r in range(0, 1001)]
    bad = [r for r in range(1, 1000) if pf[r] ** 2 < pf[r - 1] * pf[r + 1]]
    assert bad == list(range(1, 26, 2)), bad
    return {'n_max': N, 'failed_positions': nfail,
            'failures_outside_upper_half': len(outside),
            'partition_function_lc_failures_r_le_999': bad}


def check_twocolour():
    A = 100 if FULL else 50
    rows = two_colour_rows(A)
    nshape = nfail = 0
    for a in range(1, A + 1):
        for b in range(1, a + 1):
            row = rows[(a, b)]
            assert is_unimodal(row[1:]), (a, b)
            f = lc_failures(row)
            assert f == ([a + b - 1] if b >= 4 else []), (a, b)
            nshape += 1
            nfail += bool(f)
    # one colour as a cross-check of the packed knapsack
    p = pnk_table(A)
    for a in range(1, A + 1):
        assert rows[(a, 0)] == p[a], a
    sample = load('expected.json')['sample_rows']
    for key, want in sample.items():
        sh = json.loads(key)
        if len(sh) == 2 and max(sh) <= A:
            assert rows[tuple(sh)] == want
    return {'A': A, 'two_colour_shapes': nshape, 'lc_failing': nfail}


def check_top():
    exp = load('expected.json')['top']
    hashes = load('top_hashes.json')
    g = g_counts(8)
    out = {}
    for m in (1, 2, 3):
        M, F, T = top_coefficients(m, g)
        nz = {c: v for c, v in M.items() if v}
        neg = sorted([[list(c), v] for c, v in nz.items() if v < 0])
        out[str(m)] = {'classes': T, 'simplex_points': len(simplex(T, 4 * m)),
                       'nonzero': len(nz), 'negative': neg,
                       'sha256': canonical_hash(nz)}
        assert len(nz) == exp[str(m)]['nonzero'], (m, len(nz))
        assert neg == exp[str(m)]['negative'], (m, neg)
        assert canonical_hash(nz) == hashes[str(m)], m
        top = [0] * T
        top[T - 1] = 1
        if m == 3:
            pair = []
            for v in range(T - 1):
                c = [0] * T
                c[v] += 1
                c[T - 1] += 1
                pair.append(M.get(tuple(c), 0))
            c = [0] * T
            c[T - 1] = 2
            pair.append(M.get(tuple(c), 0))
            out['3']['pair_coefficients_with_top_class'] = pair
            assert pair == exp['3']['pair_coefficients_with_top_class']
        if m == 1:
            c = [0] * T
            c[T - 1] = 2
            assert M.get(tuple(c), 0) == 1
        # validate the values F_j(e) against directly computed rows
        if m == 3:
            rows = ShapeTree(16).rows
            nval = 0
            for sh, row in rows.items():
                if not sh:
                    continue
                n = sum(sh)
                e = [0] * T
                for a in sh:
                    e[min(a, T) - 1] += 1
                if sum(e) > 4 * m:
                    continue
                for j in (2, 3, 4):
                    want = row[n - j] if n - j >= 1 else 0
                    assert F[j].get(tuple(e), 0) == want, (sh, j)
                    nval += 1
            out['3']['values_checked_against_rows'] = nval
    return out


def check_bottom():
    exp = load('expected.json')
    ks = (3, 4, 5, 6)
    out = []
    for k in ks:
        r = BottomEngine(k).run()
        assert r['failing'] == exp['bottom_exceptions'][str(k)], r
        assert r['uniform_d'] == exp['bottom_uniform_d'][str(k)], r
        out.append(r)
    # one colour, all n <= 2000: the exceptions are exactly those listed
    p = pnk_table(2000)
    for k in ks:
        bad = [n for n in range(k + 1, 2001) if p[n][k] ** 2 < p[n][k - 1] * p[n][k + 1]]
        assert [[n] for n in bad] == exp['bottom_exceptions'][str(k)]
    # Theorem C thresholds (the inequality chain is a paper proof; these are numbers)
    import math
    d0 = []
    for k in range(2, 7):
        d0.append(math.ceil(max((k + 1) * math.log(factorial(k + 1)), k * k * math.log(16))))
    assert d0 == exp['theoremC_d0']
    return {'engines': out, 'theoremC_d0_k2_to_6': d0}


def onecolour_rowfn(Amax):
    p = pnk_table(Amax)

    def rowfn(alpha):
        if not alpha:
            return [1]
        assert len(alpha) == 1
        return p[alpha[0]]
    return rowfn


def wy_run(cores, rowfn, records, selftest_mass=0):
    nok = 0
    worst = 0.0
    for beta in cores:
        t0 = time.time()
        r = wy_certificate(beta, rowfn, selftest=(sum(beta) <= selftest_mass))
        worst = max(worst, time.time() - t0)
        if not r['ok']:
            raise AssertionError(r)
        key = json.dumps(list(beta))
        if key in records:
            assert r['npoly'] == records[key], (beta, r['npoly'], records[key])
        nok += 1
    return nok, round(worst, 2)


def check_wy_small():
    """(WY) for: every shape of mass <= 12 (all 271), every shape with all parts >= 2
    of mass 13..16 (154), and (a) for a <= 40.  Same ranges in fast and full mode; the
    larger ranges are in check_wy_mass (mass 17..22) and check_wy_onecolour (a > 40)."""
    rec = load('wy_records.json')['npoly']
    res = {}
    t = ShapeTree(16)
    rowfn = lambda al: t.rows[al]
    cores = [sh for n in range(1, 13) for sh in partitions(n)]
    res['all_cores_mass_le_12'] = wy_run(cores, rowfn, rec, selftest_mass=7)[0]
    cores = [sh for n in range(13, 17) for sh in partitions_min2(n)]
    res['parts_ge2_mass_13_16'] = wy_run(cores, rowfn, rec)[0]
    ofn = onecolour_rowfn(40)
    res['one_colour_a_le_40'] = wy_run([(a,) for a in range(1, 41)], ofn, rec)[0]
    return res


def check_wy_mass():
    rec = load('wy_records.json')['npoly']
    t = ShapeTree(22)
    rowfn = lambda al: t.rows[al]
    cores = [sh for n in range(17, 23) for sh in partitions_min2(n)]
    n, worst = wy_run(cores, rowfn, rec)
    per = {str(m): sum(1 for _ in partitions_min2(m)) for m in range(13, 23)}
    return {'parts_ge2_mass_17_22': n, 'cores_per_mass_13_22': per, 'slowest_core_seconds': worst}


def check_wy_onecolour():
    rec = load('wy_records.json')['npoly']
    hi = 120 if FULL else 80
    ofn = onecolour_rowfn(hi)
    n, worst = wy_run([(a,) for a in range(41, hi + 1)], ofn, rec)
    return {'one_colour_range': [41, hi], 'certified': n, 'slowest_core_seconds': worst}


def check_sharpness():
    exp = load('expected.json')
    rows = ShapeTree(12).rows
    rowfn = lambda al: rows[al]
    res = {}
    # (i) interval support cannot be dropped: beta = (2), x = e_1 + e_5
    K2 = Kernel((2,), rowfn)
    y = [sum(K2(k, r) * (1 if r in (1, 5) else 0) for r in range(1, 6)) for k in range(0, 8)]
    assert y == [0, 1, 2, 1, 0, 15, 6, 1] and lc_failures(y) == [4]
    res['interval_support_counterexample'] = y[1:]
    # (ii) index 0 adjoined: (WY) fails iff the row of beta is not LC, for all 138 SHAPES
    # of mass <= 10 (simple colours allowed), k <= 30.  Since b <= 10, k <= 30 covers every
    # k <= b+2; for k >= b+3 the index-0 terms vanish and Theorem 5.1 applies.
    fails = []
    for n in range(1, 11):
        for beta in partitions(n):
            K = Kernel(beta, rowfn)
            wy0 = all(wy_integer(K, k, rmin=0) is None for k in range(1, 31))
            core_lc = not lc_failures(rows[beta])
            assert wy0 == core_lc, beta
            if not wy0:
                fails.append(list(beta))
    assert fails == exp['index0_failures']
    res['index0_failing_shapes'] = fails
    res['index0_shapes_checked'] = sum(1 for n in range(1, 11) for _ in partitions(n))
    assert res['index0_shapes_checked'] == 138
    # Griffiths-Mezo (J. Integer Seq. 13 (2010), Art. 10.2.5): S_r(n,k) = W_k(r, 1^(n-r)).
    # Their example S_3(5,3) = 8, and their Theorem 4 recurrence, on all n <= 12.
    def GM(r, n, k):
        if r == 0:
            r = 1 if n >= 1 else 0
        if n == 0:
            return 1 if k == 0 else 0
        if n < k or n < r or k < 0:
            return 0
        sh = tuple(sorted([r] + [1] * (n - r), reverse=True)) if r >= 1 else ()
        row = rows[sh]
        return row[k] if k < len(row) else 0
    assert GM(3, 5, 3) == 8
    ngm = 0
    for n in range(2, 13):
        for r in range(0, n):
            for k in range(1, n + 1):
                rhs = k * GM(r, n - 1, k) + GM(r, n - 1, k - 1)
                for i in range(1, r // 2 + 1):
                    for j in range(2, r // i + 1):
                        rhs -= GM(r - j * i, n - 1 - j * i, k - j)
                assert GM(r, n, k) == rhs, (r, n, k)
                ngm += 1
    res['griffiths_mezo_recurrence_checked'] = ngm
    # (iii) real-rootedness is not preserved: K_(3) e_1 = W(3,1) = (1,3,2,1)
    K3 = Kernel((3,), rowfn)
    w31 = [K3(k, 1) for k in range(1, 5)]
    assert w31 == rows[(3, 1)][1:] == [1, 3, 2, 1]
    a, b, c = 2, 3, 1                    # t^3 + 2t^2 + 3t + 1
    disc = 18 * a * b * c - 4 * a ** 3 * c + a * a * b * b - 4 * b ** 3 - 27 * c * c
    assert disc == -23
    res['W(3,1)'] = w31
    res['cubic_discriminant'] = disc
    # (iv) composition K_(beta,1) = K_beta K_(1), and its failure for repeated colours
    K1 = Kernel((1,), rowfn)
    ncomp = 0
    for n in range(0, 7):
        for beta in (partitions(n) if n else [()]):
            if not beta:
                Kb = None
            else:
                Kb = Kernel(beta, rowfn)
            Kext = Kernel(tuple(sorted(beta + (1,), reverse=True)), rowfn)
            for k in range(1, 13):
                for r in range(1, 13):
                    if Kb is None:
                        prod = K1(k, r)
                    else:
                        prod = sum(Kb(k, s) * K1(s, r) for s in range(1, k + 1))
                    assert prod == Kext(k, r), (beta, k, r)
                    ncomp += 1
    res['composition_entries_checked'] = ncomp
    K22 = Kernel((2, 2), rowfn)
    col22 = [K22(k, 1) for k in range(1, 6)]
    col2x2 = [sum(K2(k, s) * K2(s, 1) for s in range(1, k + 1)) for k in range(1, 6)]
    assert col22 == [1, 8, 11, 5, 1] and col2x2 == [1, 8, 13, 6, 1]
    res['K22_column1'] = col22
    res['K2K2_column1'] = col2x2
    # (v) natural monotonicity statements that are false (Section 10)
    def W(sh, k):
        row = rows[tuple(sorted(sh, reverse=True))]
        return row[k] if 0 <= k < len(row) else 0
    assert Fraction(W((3,), 3), W((3,), 2)) == 1 and Fraction(W((4,), 3), W((4,), 2)) == Fraction(1, 2)
    assert Fraction(W((3, 1), 3), W((3, 1), 2)) == Fraction(2, 3)
    assert (W((8, 2, 1), 9), W((8, 2, 1), 8)) == (15, 33)
    assert (W((8, 2, 2), 9), W((8, 2, 2), 8)) == (59, 130)
    assert (W((6, 1, 1), 7), W((6, 1, 1), 6)) == (4, 9)
    assert (W((6, 1, 1, 1), 7), W((6, 1, 1, 1), 6)) == (21, 48)
    assert W((1,), 2) * W((1, 1, 1), 2) == 0 and W((1,), 1) * W((1, 1, 1), 3) == 1
    slice2 = Counter()
    for p in brute_partitions((3, 1, 1)):
        if len(set(p)) == 2:
            slice2[len(p)] += 1
    assert [slice2[k] for k in (2, 3, 4)] == [7, 1, 1]
    means = {}
    for k in (4, 5):
        ps = [p for p in brute_partitions((2, 2, 1)) if len(p) == k]
        means[k] = Fraction(sum(len(set(p)) for p in ps), len(ps))
    assert means == {4: Fraction(16, 5), 5: Fraction(3)}
    res['false_substitutes'] = 'all seven counterexamples reproduced'
    # (vi) Stirling rows are log-concave (classical; numerical sanity check only)
    S2 = stirling2_rows(200)
    assert all(not lc_failures(S2[j]) for j in range(1, 201))
    # (vii) hand-checkable kernel K_(1): (WY) for k <= 60 by integers
    assert all(wy_integer(K1, k) is None for k in range(2, 61))
    return res


# assembled from pieces so that this file does not match its own patterns
FORBIDDEN = ['/' + 'Users/', '/' + 'home/', 'work' + '_ai', '63' + '_', 'C:' + '\\']


def check_audit():
    res = {}
    manifest = json.loads((ROOT / 'certificate_manifest.json').read_text())
    for rel, meta in manifest.items():
        data = (ROOT / rel).read_bytes()
        assert len(data) == meta['bytes'], rel
        assert hashlib.sha256(data).hexdigest() == meta['sha256'], rel
    res['manifest_entries'] = len(manifest)
    total = 0
    for path in ROOT.rglob('*'):
        if path.is_file():
            total += path.stat().st_size
            if path.suffix in ('.md', '.py', '.json', '.txt'):
                text = path.read_text(encoding='utf-8')
                for bad in FORBIDDEN:
                    assert bad not in text, (str(path.relative_to(ROOT)), bad)
    res['folder_bytes'] = total
    assert total < 15 * 10 ** 6
    # rendering conventions of paper.md (source level only)
    text = (ROOT / 'paper.md').read_text(encoding='utf-8')
    for bad in ('\\{', '\\}', '\\#', '$$'):
        assert bad not in text, ('forbidden sequence in paper.md', bad)
    infence = False
    for ln, line in enumerate(text.split('\n'), 1):
        if line.startswith('```'):
            infence = not infence
            continue
        if infence:
            continue
        segs = re.findall(r'\$([^$]+)\$', line)
        for s in segs:
            assert '*' not in s, (ln, s)
            if line.lstrip().startswith('|'):
                assert '|' not in s, (ln, s)
    assert not infence
    res['privacy'] = 'pass'
    res['source_rendering'] = 'pass'
    return res


CHECKS = {
    'rows': check_rows,
    'onecolour': check_onecolour,
    'twocolour': check_twocolour,
    'top': check_top,
    'bottom': check_bottom,
    'wy_small': check_wy_small,
    'wy_mass': check_wy_mass,
    'wy_onecolour': check_wy_onecolour,
    'sharpness': check_sharpness,
    'audit': check_audit,
}


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if len(args) != 1 or args[0] not in CHECKS:
        print('usage: verify.py <check> [--full]; checks: ' + ', '.join(CHECKS))
        sys.exit(2)
    name = args[0]
    t0 = time.time()
    ok = True
    try:
        result = CHECKS[name]()
    except Exception as exc:                  # any exception is a failed check
        ok = False
        result = {'failed': type(exc).__name__ + ': ' + repr(exc)[:2000]}
    peak = 0
    if resource is not None:
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if sys.platform != 'darwin':
            peak *= 1024                      # Linux reports kilobytes
    out = {'check': name, 'mode': 'full' if FULL else 'fast', 'ok': ok,
           'seconds': round(time.time() - t0, 3), 'peak_rss_bytes': peak, 'result': result}
    print(json.dumps(out, sort_keys=True))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
