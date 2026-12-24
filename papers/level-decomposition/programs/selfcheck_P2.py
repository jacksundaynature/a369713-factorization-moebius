"""Self-check: (P2) |K_lvl^{-1}(X,X')| <= 4^{Phi(X)-Phi(X')} for general blues (E* levels), and A(X) >= |w(X)|."""
import sys
from abs_chain import below, Kinv, A
from lemma_Estar import theta
from core import w, canon
def Phi(X): return sum(v[0] - 1 for v in X)
worst = 0; n = 0; bad = 0
for P in [((6, 4), (5, 3)), ((5, 3), (4, 2), (3, 2)), ((4, 3), (3, 3), (2, 1)), ((7, 5),), ((4, 4), (4, 4)), ((3, 2), (3, 2), (5, 1), (4, 1))]:
    P = canon(P)
    for X in below(P):
        t = theta(X)
        if t == 0: continue
        for Y in below(X):
            if theta(Y) == t:
                k = Kinv(X, Y); n += 1
                worst = max(worst, abs(k) / 4 ** (Phi(X) - Phi(Y)))
        if A(X) < abs(w(X)): bad += 1
print("pairs", n, "max |Kinv|/4^dPhi", worst, "A<|w| violations", bad)
