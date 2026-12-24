"""For {(k,k)}: signed sums p_i and absolute sums A_i of the terms of the level expansion with exactly i level changes.
Checks: sum p_i = w (core recurrence); for k<=8 sum A_i = A of the release. usage: graded.py k"""
import sys, time
from functools import lru_cache
from core import cPQ, w
from abs_chain import below, Kinv
from lemma_Estar import theta
@lru_cache(maxsize=None)
def G(X):
    t = theta(X)
    if t == 0: v = w(X); return ((v,), (abs(v),))
    p, q = {}, {}
    for Z in below(X):
        if theta(Z) != t: continue
        k = Kinv(X, Z)
        if not k: continue
        for Q in below(Z):
            if theta(Q) < t:
                c = cPQ(Z, Q)
                if c:
                    gp, gq = G(Q)
                    for i, x in enumerate(gp): p[i + 1] = p.get(i + 1, 0) - k * c * x
                    for i, x in enumerate(gq): q[i + 1] = q.get(i + 1, 0) + abs(k * c) * x
    n = max(q) + 1
    return tuple(p.get(i, 0) for i in range(n)), tuple(q.get(i, 0) for i in range(n))
t0 = time.time(); k = int(sys.argv[1]); X = ((k, k),)
p, q = G(X); nu = w(X); P = sum(map(abs, p)); A = sum(q)
print(f"k={k} nu={nu} sum p={sum(p)} ok={sum(p)==nu} A={A} sum|p_i|={P}")
print("  p_i ", list(p)); print("  A_i ", list(q))
print("  |p_i|/A_i ", ["%.2e" % (abs(x) / y) if y else "-" for x, y in zip(p, q)])
print(f"  within same i: sum|p_i|/A = {P/A:.3e};  between i: |nu|/sum|p_i| = {abs(nu)/P:.3e};  total |nu|/A = {abs(nu)/A:.3e};  t={time.time()-t0:.1f}s", flush=True)
