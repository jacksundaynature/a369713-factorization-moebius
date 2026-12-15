"""Referee re-implementation of the Theorem B engine (types 'exact' / '>= M'), with the
uniform bound from uniform.py (normalisations kept apart) and an independent exact W_k:
  W_k(lam) = sum_{mu |- k} z_mu^{-1} [x^lam] prod_r (P_r - 1)^{m_r},  P_r = prod_i (1-x_i^r)^{-1}
(nonempty blocks; expand (P_r-1)^{m_r} binomially)."""
from fractions import Fraction as Fr
from math import comb, factorial, prod
from itertools import product as iprod
from functools import lru_cache
import sys, json, time
from uniform import partitions, z, fcoef, mq, maj, d0

@lru_cache(maxsize=None)
def fvec(jvec, a):
    """[x^a] prod_r (1-x^r)^{-j_r}; jvec = tuple of (r, j_r)"""
    s = [1] + [0] * a
    for r, j in jvec:
        for _ in range(j):
            for i in range(r, a + 1): s[i] += s[i - r]
    return s[a]

def W_exact(lam, k):
    if k < 0: return 0
    if k == 0: return 0 if lam else 1
    tot = Fr(0)
    for mu in partitions(k):
        from collections import Counter
        mult = sorted(Counter(mu).items())
        acc = 0
        for js in iprod(*[range(m + 1) for _, m in mult]):
            sign = 1; coef = 1
            for (r, m), j in zip(mult, js):
                coef *= comb(m, j); sign *= (-1) ** (m - j)
            jvec = tuple((r, j) for (r, m), j in zip(mult, js) if j)
            acc += sign * coef * prod(fvec(jvec, a) for a in lam)
        tot += Fr(acc, z(mu))
    assert tot.denominator == 1
    return int(tot)

class Eng:
    def __init__(self, k):
        self.k = k
        self.parts = {q: [(mu, Fr(1, z(mu))) for mu in partitions(q)] for q in range(1, k + 2)}
    def b(self, mu, q, a): return Fr(fcoef(mu, a), mq(q, a))
    def up(self, q, ex, nL, M):
        s = Fr(1, factorial(q))
        for mu, w in self.parts[q]:
            if len(mu) < q:
                s += w * prod((self.b(mu, q, a) for a in ex), start=Fr(1)) * maj(mu, q, M) ** nL
        return s
    def low(self, q, ex, nL, M):
        if q == 1: return Fr(1)
        s = Fr(1, factorial(q))
        for mu, w in self.parts[q - 1]:
            s -= w * prod((self.b(mu, q, a) for a in ex), start=Fr(1)) * maj(mu, q, M) ** nL
        return s
    def rho(self, a):
        k = self.k; return Fr((a + k) * (k - 1), (a + k - 1) * k)
    def ok(self, ex, nL, M):
        k = self.k
        lo = self.low(k, ex, nL, M)
        if lo < 0: return False
        P = prod((self.rho(a) for a in ex), start=Fr(1)) * self.rho(M) ** nL
        return lo * lo >= P * self.up(k - 1, ex, nL, M) * self.up(k + 1, ex, nL, M)

def run(k):
    E = Eng(k); D0 = d0(k)
    st = {"k": k, "d0": D0, "types": 0, "direct": 0, "fail": []}
    sys.setrecursionlimit(100000)
    def solve(ex, nL, M):
        st["types"] += 1
        if nL == 0:
            if E.ok(ex, 0, M): return
            lam = tuple(sorted(ex, reverse=True)); st["direct"] += 1
            w = [W_exact(lam, q) for q in (k - 1, k, k + 1)]
            if w[1] ** 2 < w[0] * w[2]: st["fail"].append(lam)
            return
        if E.ok(ex, nL, M): return
        solve(ex + [M], nL - 1, M)
        solve(ex, nL, M + 1)
    for d in range(1, D0):
        solve([], d, 1)
    return st

if __name__ == "__main__":
    for k in map(int, sys.argv[1:]):
        t = time.time(); st = run(k); st["sec"] = round(time.time() - t, 1)
        print(json.dumps(st), flush=True)
