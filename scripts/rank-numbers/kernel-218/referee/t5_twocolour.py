"""Exact (a,b), a,b<=N: unimodality and LC-failure pattern (ANS-218 Section 6 row 1, subrange)."""
import sys, time
from ref import dp_rows, lc_fail, unimodal
N = int(sys.argv[1]); t = time.time()
rows = dp_rows((N, N))
nonuni = []; pattern_bad = []
for a in range(1, N + 1):
    for b in range(1, a + 1):
        r = rows[(a, b)]; r = r[:a + b + 1]
        if not unimodal(r[1:]): nonuni.append((a, b))
        f = lc_fail(r)
        expect = [a + b - 1] if b >= 4 else []
        if f != expect: pattern_bad.append((a, b, f))
print("N", N, "shapes", N * (N + 1) // 2, "non-unimodal", nonuni, "LC pattern deviations", pattern_bad[:10], "sec", round(time.time() - t, 1))
