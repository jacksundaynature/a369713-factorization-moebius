"""Spot check of Section 7 families (small ranges) with own DP rows."""
from ref import dp_rows, lc_fail, unimodal
bad = []; n = 0
fams = [(a,) + (2,)*l for a in range(3, 9) for l in range(1, 5)] + \
       [(a, b) + (2,)*l for a in range(4, 7) for b in range(4, a+1) for l in range(1, 3)] + \
       [(a,) + (3,)*l for a in range(4, 9) for l in range(1, 4)]
for lam in fams:
    lam = tuple(sorted(lam, reverse=True)); r = dp_rows(lam)[lam]; n += 1
    if lc_fail(r) or not unimodal(r[1:]): bad.append(lam)
print("family shapes", n, "LC/unimodality failures", bad)
