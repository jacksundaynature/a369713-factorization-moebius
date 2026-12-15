"""Referee re-implementation of the 'uniform for d >= d0' bound of ANS-222 Section 2,
keeping the two normalisations apart:
  up(q):   mu |- q, mu != 1^q, b = f_mu / m_q
  low(k):  mu |- k-1,          b = f_mu / m_k
Compares with the author's d0 (bottomk_k.json)."""
from fractions import Fraction as Fr
from math import comb, factorial
from functools import lru_cache
from collections import Counter
import sys

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p): yield (p,) + rest

def z(mu):
    r = 1
    for part, mult in Counter(mu).items(): r *= part ** mult * factorial(mult)
    return r

@lru_cache(maxsize=None)
def fcoef(mu, a):
    s = [1] + [0] * a
    for part in mu:
        for i in range(part, a + 1): s[i] += s[i - part]
    return s[a]

def mq(q, a): return comb(a + q - 1, q - 1)

def maj(mu, q, M):  # majorant of f_mu(a)/m_q(a) for a >= M, len(mu) < q
    c = len(mu); v = Fr(1)
    for j in range(c, q): v *= Fr(j, M + j)
    return v

def sup_b(mu, q, M0=60):
    return max([Fr(fcoef(mu, a), mq(q, a)) for a in range(1, M0)] + [maj(mu, q, M0)])

def d0(k, buggy=False, dmax=400):
    Sup = {q: [(Fr(1, z(mu)), sup_b(mu, q)) for mu in partitions(q) if len(mu) < q] for q in (k - 1, k + 1)}
    Slow = [(Fr(1, z(mu)), sup_b(mu, k)) for mu in partitions(k - 1)]
    if buggy:  # reproduce the dictionary collision: up(k-1) uses f/m_k
        Sup[k - 1] = [(Fr(1, z(mu)), sup_b(mu, k)) for mu in partitions(k - 1) if len(mu) < k - 1]
    rho1 = Fr((1 + k) * (k - 1), k * k)
    for d in range(1, dmax):
        up = lambda q: Fr(1, factorial(q)) + sum(w * s ** d for w, s in Sup[q])
        low = Fr(1, factorial(k)) - sum(w * s ** d for w, s in Slow)
        if low >= 0 and low ** 2 - rho1 ** d * up(k - 1) * up(k + 1) >= 0:
            return d
    return None

if __name__ == "__main__":
    for k in map(int, sys.argv[1:]):
        print("k", k, "correct d0", d0(k), "buggy-collision d0", d0(k, buggy=True), flush=True)
