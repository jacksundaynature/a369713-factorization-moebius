"""Brute-force sanity check of kernel preservation on random interval-supported LC inputs."""
import random
from fractions import Fraction
from core import kernel_poly_coeffs
random.seed(218)
def rand_lc(s):
    # decreasing ratios
    ratios = sorted([Fraction(random.randint(1, 60), random.randint(1, 20)) for _ in range(s-1)], reverse=True)
    x = [Fraction(1)]
    for q in ratios: x.append(x[-1]*q)
    return x  # x_1..x_s
def is_lc(y):
    return all(y[i]**2 >= y[i-1]*y[i+1] for i in range(1, len(y)-1))
tot = bad = 0
for beta in [(4,), (6,), (3,3), (4,4), (2,2,1), (5,2)]:
    K = kernel_poly_coeffs(beta); b = sum(beta)
    for trial in range(150):
        s = random.randint(1, 12); x = rand_lc(s)
        y = [sum(K(kk, r)*x[r-1] for r in range(1, s+1)) for kk in range(1, s+b+1)]
        tot += 1
        if not is_lc(y): bad += 1; print("FAIL", beta, x)
    # internal-zero input (outside hypothesis) to show necessity of interval support
    x = [1, 0, 0, 0, 1]
    y = [sum(K(kk, r)*x[r-1] for r in range(1, 6)) for kk in range(1, 6+b)]
    print(beta, "internal-zero input LC?", is_lc(y))
print("random tests", tot, "failures", bad)
