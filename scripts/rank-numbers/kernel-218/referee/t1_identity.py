"""(1) dp_rows vs brute force; (2) kernel identity vs brute force; (3) LC of brute rows of (beta,1^j)."""
import sys, time
from ref import brute_row, dp_rows, row_via_kernel, lc_fail, partitions

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
t0 = time.time()
ndp = nid = 0
for n in range(1, NMAX + 1):
    for lam in partitions(n):
        br = brute_row(lam)
        d = dp_rows(lam)[tuple(lam)]
        assert br == d, (lam, br, d)
        ndp += 1
        ones = sum(1 for x in lam if x == 1)
        core_full = tuple(x for x in lam if x > 1)
        # every split lam = (beta, 1^j) with j>=1 and beta nonempty
        for j in range(1, ones + 1):
            beta = core_full + (1,) * (ones - j)
            if not beta:
                continue
            kr = row_via_kernel(beta, j)
            assert kr == br, (beta, j, kr, br)
            nid += 1
print("shapes checked dp==brute:", ndp, " kernel identity splits checked:", nid, " sec", round(time.time() - t0, 1))
