"""A(X) = sum over level-stratified chains of |products| (the quantity that Theorem D'' bounds).
A(X) = sum_{X' same level <= X} |Kinv(X,X')| * sum_{Q <= X', lower level} |c(X',Q)| * A(Q);  A(thin X) = |w(X)|.
Compare with |w(X)| for X = {(a,b)}."""
import sys, time
from functools import lru_cache
from core import cores_below, cPQ, canon, w
from lemma_Estar import theta
@lru_cache(maxsize=None)
def below(X): return tuple(cores_below(X))
@lru_cache(maxsize=None)
def belowset(X): return frozenset(below(X))
@lru_cache(maxsize=None)
def Kinv(X, Y):
    if X == Y: return 1
    t = theta(X)
    return -sum(cPQ(X, Z) * Kinv(Z, Y) for Z in below(X) if Z != X and theta(Z) == t and Y in belowset(Z))
@lru_cache(maxsize=None)
def A(X):
    t = theta(X)
    if t == 0: return abs(w(X))
    s = 0
    for Xp in below(X):
        if theta(Xp) != t: continue
        k = abs(Kinv(X, Xp))
        if k == 0: continue
        s += k * sum(abs(cPQ(Xp, Q)) * A(Q) for Q in below(Xp) if theta(Q) < t)
    return s
if __name__ == "__main__":
    t0 = time.time()
    for (a, b) in [tuple(map(int, x.split(','))) for x in sys.argv[1:]]:
        P = ((a, b),); v = w(P); s = A(P)
        print((a, b), "nu =", v, " A =", s, " A/|nu| =", round(s / max(1, abs(v)), 2), " A^(1/(a+b)) =", round(s ** (1 / (a + b)), 3), " t=%.1fs" % (time.time() - t0), flush=True)
