"""As lead_defect.py, for k given on the command line, compared with (8A+4B)/(15 prod lam'!)."""
import sys
from fractions import Fraction as F
from math import factorial, comb
from core import partitions
from scripts_defect import scripts
from defect_check import T
from fit import interp
def lead(w, k):
    deg = k + w.count('a')
    return interp([(j, F(T(j, w))) for j in range(1, deg+2)])[-1]
for k in map(int, sys.argv[1:]):
    for lamp in partitions(k):
        if 1 in lamp: continue
        sc = scripts(lamp)
        c2 = 2**k*sum(c*lead(w, k) for (w, df), c in sc.items() if df and w.count('m') == 2)
        A = sum(3*comb(l, 4) for l in lamp)
        B = sum(comb(lamp[a], 2)*comb(lamp[b], 2) for a in range(len(lamp)) for b in range(a+1, len(lamp)))
        prod = 1
        for l in lamp: prod *= factorial(l)
        pred = F(8*A+4*B, 15*prod)
        print(k, lamp, "c2 =", c2, "pred =", pred, c2 == pred, "scripts:", sum(sc.values()), flush=True)
