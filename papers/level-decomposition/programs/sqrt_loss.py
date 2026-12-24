"""Where does the sqrt(a) loss in Theorem D' come from?  For j=1 cores P = {(m,2)} + R:
F1(P) = sum_{X' same level, Kinv(P,X')!=0} sum_{Q lower, c(X',Q)!=0} 4^{Phi(Q)-Phi(X')}   (the factor D' bounds by N(a)^2, with 2 per c)
nX = #{X'}, nQ = #{(X',Q)}, d = #distinct values in R, A(P)/4^Phi(P), |w(P)|."""
import sys, math
from abs_chain import below, Kinv, A
from lemma_Estar import theta
from core import cPQ, canon, w
def Phi(X): return sum(v[0] - 1 for v in X)
def stats(P):
    t = theta(P); F1 = 0.0; nX = nQ = 0
    for Xp in below(P):
        if theta(Xp) != t or Kinv(P, Xp) == 0: continue
        nX += 1
        for Q in below(Xp):
            if theta(Q) < t and cPQ(Xp, Q):
                nQ += 1; F1 += 4.0 ** (Phi(Q) - Phi(Xp))
    return nX, nQ, F1, A(P) / 4 ** Phi(P), w(P)
for L in range(2, 8):
    R = list(range(2, L + 1)); m = 3
    P = canon([(m, 2)] + [(l, 1) for l in R]); a = sum(v[0] for v in P)
    nX, nQ, F1, Ar, wv = stats(P)
    print("staircase L=%d a=%d d=%d: #X'=%d #(X',Q)=%d F1=%.2f A/4^Phi=%.4f |w|=%d" % (L, a, len(R), nX, nQ, F1, Ar, abs(wv)), flush=True)
for k in range(1, 6):
    R = [3] * k; P = canon([(3, 2)] + [(l, 1) for l in R]); a = sum(v[0] for v in P)
    nX, nQ, F1, Ar, wv = stats(P)
    print("equal parts 3^%d a=%d d=1: #X'=%d #(X',Q)=%d F1=%.2f A/4^Phi=%.4f |w|=%d" % (k, a, nX, nQ, F1, Ar, abs(wv)), flush=True)
