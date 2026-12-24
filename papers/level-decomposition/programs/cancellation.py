"""Reads ../output/signed_levels.txt (coefficients p_k,i by number i of level changes) and prints
|p_8(z)| / sum_i |p_8,i| z^i for several z, and whether the signs of the coefficients alternate."""
import ast, os
from fractions import Fraction as F
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "output", "signed_levels.txt")
for line in open(path):
    if "coeffs" not in line: continue
    k = ast.literal_eval(line.split(" w =")[0]); c = ast.literal_eval(line.split("changes:")[1].strip())
    nz = [x for x in c if x]
    print(k, "signs alternate:", all(p * q < 0 for p, q in zip(nz, nz[1:])), " sum of |coefficients|:", sum(map(abs, c)))
    if k == (8, 8):
        for z in (F(1, 4), F(1, 2), F(3, 4), F(1), F(5, 4), F(3, 2), F(2)):
            p = sum(x * z ** i for i, x in enumerate(c)); s = sum(abs(x) * z ** i for i, x in enumerate(c))
            print("   z=%s  p=%.1f  |p|/sum|terms|=%.4f" % (z, p, abs(p) / s))
