"""Theorem C: thresholds, and LC at position k for random shapes with d just below / at / above d0(k)."""
import math, random
from engine import W_exact
def d0(k): return math.ceil(max((k+1)*math.log(math.factorial(k+1)), k*k*math.log(16)))
random.seed(224)
print("d0:", {k: d0(k) for k in range(2, 10)})
for k in range(2, 9):
    res = []
    for d in sorted({2, 3, d0(k)-1, d0(k), d0(k)+1}):
        fails = 0
        for trial in range(6):
            lam = tuple(sorted((random.choice([1,1,2,3,4,5,8,13,30]) for _ in range(d)), reverse=True))
            w = [W_exact(lam, q) for q in (k-1, k, k+1)]
            fails += w[1]**2 < w[0]*w[2]
        res.append((d, fails))
    print("k", k, "(d, failures in 6 random shapes):", res, flush=True)
# hypothesis check of the four inequalities in the proof at d = d0(k), exact rationals via floats with margin
for k in range(2, 30):
    d = d0(k)
    c1 = ((k-1)/k)**d <= 1/(2*math.factorial(k)); c2 = ((k-2)/(k-1))**d <= 1/math.factorial(k-1)
    c3 = (k/(k+1))**d <= 1/math.factorial(k+1); c4 = (1-1/k**2)**d <= 1/16
    if not (c1 and c2 and c3 and c4): print("proof step fails at k", k, c1, c2, c3, c4)
print("proof steps checked k=2..29 at d=d0(k)")
