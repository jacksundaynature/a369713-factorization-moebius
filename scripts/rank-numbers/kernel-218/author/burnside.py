"""Exact rank rows for shapes with all parts <= A via slot-Burnside:
H_q(lam) = sum_{mu |- q} z_mu^{-1} prod_i [x^{lam_i}] prod_r (1-x^r)^{-m_r(mu)},
W_q = H_q - H_{q-1}. The coefficient only depends on (m_1..m_A); the cycles of
length > A contribute E_A(n) = [x^n] (1-x)^{-1} exp(-sum_{r<=A} x^r/r)."""
from fractions import Fraction
from math import factorial, comb
from functools import lru_cache
import sys, json

def series_E(A, N):
    # exp(-sum_{r<=A} x^r / r) up to x^N, then multiply by 1/(1-x)
    f = [Fraction(0)]*(N+1)
    for r in range(1, A+1):
        if r <= N: f[r] -= Fraction(1, r)
    # exp of power series g with g0=0: e' = g' e
    e = [Fraction(0)]*(N+1); e[0] = Fraction(1)
    gp = [ (i+1)*f[i+1] for i in range(N) ]
    for n in range(1, N+1):
        e[n] = sum(gp[i]*e[n-1-i] for i in range(n)) / n
    out = []; s = Fraction(0)
    for n in range(N+1):
        s += e[n]; out.append(s)
    return out

def coeff_table(A, ms):
    # [x^c] prod_{r<=A} (1-x^r)^{-m_r} for c=0..A
    poly = [1] + [0]*A
    for r, m in enumerate(ms, start=1):
        for _ in range(m):
            for c in range(r, A+1):
                poly[c] += poly[c-r]
    return poly

def tuples(A, N):
    def rec(r, rem):
        if r > A:
            yield (); return
        for m in range(rem//r + 1):
            for t in rec(r+1, rem - r*m):
                yield (m,) + t
    return rec(1, N)

def rank_row_burnside(lam):
    lam = [p for p in lam if p > 0]
    A = max(lam); N = sum(lam)
    E = series_E(A, N)
    acc = [Fraction(0)]*(N+1)  # acc[s] = sum over tuples with weight s
    for ms in tuples(A, N):
        s = sum(r*m for r, m in enumerate(ms, start=1))
        w = Fraction(1)
        for r, m in enumerate(ms, start=1):
            w /= (r**m) * factorial(m)
        ct = coeff_table(A, ms)
        p = 1
        for li in lam:
            p *= ct[li]
            if p == 0: break
        if p: acc[s] += w*p
    H = [sum(acc[s]*E[q-s] for s in range(q+1)) for q in range(N+1)]
    W = [H[0]] + [H[q]-H[q-1] for q in range(1, N+1)]
    assert all(x.denominator == 1 for x in W), "non-integer"
    return tuple(int(x) for x in W)

if __name__ == "__main__":
    from core import rank_row
    for lam in [(3,3,3),(3,2,1),(4,4),(3,3,2,1,1),(2,2,2,2)]:
        print(lam, rank_row_burnside(lam) == rank_row(lam))
