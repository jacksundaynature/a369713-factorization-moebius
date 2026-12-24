"""W_z(X) = -z * sum_{X'} Kinv(X,X') sum_{Q lower} c(X',Q) W_z(Q); W_z(thin) = w. Polynomial in z (list of coeffs).
w = W_1. Print coefficients for {(k,k)} and {(a,b)}."""
import sys, time
from functools import lru_cache
from core import cPQ, canon, w
from abs_chain import below, Kinv
from lemma_Estar import theta
def padd(p, q, s=1):
    n = max(len(p), len(q)); r = [0] * n
    for i, x in enumerate(p): r[i] += x
    for i, x in enumerate(q): r[i] += s * x
    return r
@lru_cache(maxsize=None)
def W(X):
    t = theta(X)
    if t == 0: return (w(X),)
    acc = []
    for Xp in below(X):
        if theta(Xp) != t: continue
        k = Kinv(X, Xp)
        if k == 0: continue
        for Q in below(Xp):
            if theta(Q) < t:
                c = cPQ(Xp, Q)
                if c: acc = padd(acc, [0] + [-k * c * x for x in W(Q)])
    return tuple(acc)
for arg in sys.argv[1:]:
    a, b = map(int, arg.split(','))
    p = W(((a, b),))
    print((a, b), "w =", w(((a, b),)), "sum =", sum(p), "coeffs by #level changes:", list(p), flush=True)
