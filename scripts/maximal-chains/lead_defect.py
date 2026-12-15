"""Leading n^-2 coefficient of (O-C)/M_n for (lam',1^j): only scripts with exactly two merges
can be defective at order j^(2k-2); such a script is defective iff both merges create the
same vector u (|u|=2) and the second merge precedes the first absorption of u
(then lift orbits = 2 exactly)."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import factorial
from core import partitions
from scripts_defect import scripts
from defect_check import T
from fit import interp
def lead(w, k):
    deg = k + w.count('a')
    pts = [(j, F(T(j, w))) for j in range(1, deg+2)]
    return interp(pts)[-1], deg
for k in range(4, 8):
    for lamp in partitions(k):
        if 1 in lamp: continue
        sc = scripts(lamp)
        # restrict to scripts with exactly two merges, defective
        tot = F(0)
        for (w, df), c in sc.items():
            if df and w.count('m') == 2:
                lc, deg = lead(w, k); assert deg == 2*k-2
                tot += c*lc
        c2 = tot*2**k   # (O-C)/M_n ~ c2 / n^2
        prod = 1
        for l in lamp: prod *= factorial(l)
        # number of ordered pairs of disjoint 'equal 2-blocks' : sum_u (#ways to choose 2 disjoint atom-pairs of type u)
        d = len(lamp); ways = 0
        for a in range(d):
            for b in range(a, d):
                if a == b and lamp[a] >= 4:
                    l = lamp[a]; ways += l*(l-1)*(l-2)*(l-3)//8
                if a != b and lamp[a] >= 2 and lamp[b] >= 2:
                    ways += lamp[a]*(lamp[a]-1)*lamp[b]*(lamp[b]-1)//2
        print(lamp, "c2 =", c2, " c2*prod/ways =", (c2*prod/ways) if ways else None, " ways(double-transp. of type u+u) =", ways)
