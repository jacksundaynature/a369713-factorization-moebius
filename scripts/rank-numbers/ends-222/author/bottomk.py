"""Generic proof engine for W_k^2 >= W_{k-1} W_{k+1} for all shapes (small fixed k).
H_q = sum_{mu |- q} z_mu^{-1} prod_i f_mu(a_i), f_mu(a) = [x^a] prod_r (1-x^r)^{-m_r(mu)};
W_q = H_q - H_{q-1}.  m_q(a) = f_{1^q}(a) = C(a+q-1, q-1).  With b = f/m_q:
  W_q/M_q in [1/q! - sum_{mu|-q-1} prod b_mu/z_mu ,  1/q! + sum_{mu|-q, mu != 1^q} prod b_mu/z_mu],
  D/M_k^2 >= low_k^2 - P * up_{k-1} * up_{k+1},  P = prod rho_k(a_i),
  rho_k(a) = m_{k-1}(a) m_{k+1}(a) / m_k(a)^2 = (a+k)(k-1)/((a+k-1)k)  (decreasing in a).
Tail majorant (a >= M): f_mu(a) <= C(a+c-1, c-1), c = #cycles, so b <= prod_{j=c}^{q-1} j/(M+j).
All in exact rationals. Types: exact coordinates + nL coordinates known only to be >= M."""
from fractions import Fraction as Fr
from math import comb, factorial, prod
from functools import lru_cache
import sys, json

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n-p, p): yield (p,) + rest

def zee(mu):
    from collections import Counter
    z = 1
    for r, m in Counter(mu).items(): z *= r**m * factorial(m)
    return z

@lru_cache(maxsize=None)
def f(mu, a):
    poly = [1] + [0]*a
    for r in mu:
        for c in range(r, a+1): poly[c] += poly[c-r]
    return poly[a]

def m(q, a): return comb(a+q-1, q-1)

def exact_W(lam, q):
    if q < 0: return 0
    if q == 0: return 0 if lam else 1
    H = lambda s: sum(Fr(prod(f(mu, a) for a in lam), zee(mu)) for mu in partitions(s)) if s > 0 else Fr(0 if lam else 1)
    v = H(q) - H(q-1); assert v.denominator == 1; return int(v)

class Engine:
    def __init__(self, k):
        self.k = k
        self.P = {q: [(mu, Fr(1, zee(mu))) for mu in partitions(q)] for q in range(1, k+2)}
    def b_exact(self, mu, q, a): return Fr(f(mu, a), m(q, a))
    def b_tail(self, mu, q, M):
        c = len(mu)
        if c >= q: return Fr(1)  # only mu = 1^q (ratio exactly 1)
        return prod((Fr(j, M+j) for j in range(c, q)), start=Fr(1))
    def bounds(self, q, exact, nL, M):
        """(low, up) for W_q/M_q"""
        if q == 0: return (Fr(0), Fr(0))
        def term(mu, qq):
            return prod((self.b_exact(mu, qq, a) for a in exact), start=Fr(1)) * self.b_tail(mu, qq, M)**nL
        up = Fr(1, factorial(q)) + sum(w*term(mu, q) for mu, w in self.P[q] if len(mu) < q)
        low = Fr(1, factorial(q)) - (sum(w*term(mu, q) for mu, w in self.P[q-1]) if q >= 2 else 0)
        return low, up
    def rho(self, a):
        k = self.k; return Fr((a+k)*(k-1), (a+k-1)*k)
    def check_type(self, exact, nL, M):
        k = self.k
        lowk, _ = self.bounds(k, exact, nL, M)
        if lowk < 0: return False
        _, up1 = self.bounds(k-1, exact, nL, M)
        _, up2 = self.bounds(k+1, exact, nL, M)
        P = prod((self.rho(a) for a in exact), start=Fr(1)) * self.rho(M)**nL
        return lowk**2 - P*up1*up2 >= 0
    def sup_b(self, mu, q, M0=60):
        return max([self.b_exact(mu, q, a) for a in range(1, M0)] + [self.b_tail(mu, q, M0)])
    def uniform_d0(self, dmax=200):
        k = self.k
        # two separate tables (a former shared key (mu,q) let the second overwrite the first; fixed after referee ANS-224)
        Sup = {(mu, q): self.sup_b(mu, q) for q in range(1, k+2) for mu, _ in self.P[q] if len(mu) < q}      # f_mu/m_q, mu |- q
        Slo = {(mu, q): self.sup_b(mu, q+1) for q in range(1, k+1) for mu, _ in self.P[q]}                    # f_mu/m_{q+1}, mu |- q
        rho1 = self.rho(1)
        for d in range(1, dmax):
            def up(q):
                return Fr(1, factorial(q)) + sum(w*Sup[(mu, q)]**d for mu, w in self.P[q] if len(mu) < q)
            lowk = Fr(1, factorial(k)) - sum(w*Slo[(mu, k-1)]**d for mu, w in self.P[k-1])
            if lowk >= 0 and lowk**2 - rho1**d*up(k-1)*up(k+1) >= 0:
                return d
        return None

def run(k, maxdepth=2000):
    E = Engine(k); d0 = E.uniform_d0()
    log = {"k": k, "d0": d0, "types": 0, "direct": [], "fail": []}
    def solve(exact, nL, M, depth=0):
        log["types"] += 1
        if nL == 0:
            if E.check_type(exact, 0, M): return True
            lam = sorted(exact, reverse=True)
            Wm, W0, Wp = exact_W(lam, k-1), exact_W(lam, k), exact_W(lam, k+1)
            ok = W0*W0 >= Wm*Wp
            log["direct"].append(lam)
            if not ok: log["fail"].append(lam)
            return True
        if E.check_type(exact, nL, M): return True
        if depth > maxdepth: raise RuntimeError("depth")
        return solve(exact + [M], nL-1, M, depth+1) and solve(exact, nL, M+1, depth+1)
    for d in range(1, d0):
        solve([], d, 1)
    return log

if __name__ == "__main__":
    k = int(sys.argv[1])
    log = run(k)
    print("k", k, "uniform for d >=", log["d0"], "types", log["types"], "direct shapes", len(log["direct"]), "failing shapes", log["fail"])
    json.dump(log, open(f"bottomk_{k}.json", "w"))
