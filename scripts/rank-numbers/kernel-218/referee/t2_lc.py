"""LC (and unimodality) of W(beta,1^j) via the brute-force-verified kernel identity."""
import sys, time
from ref import kernel, stirling2, lc_fail, unimodal, partitions

def rows(beta, jmax):
    K, _ = kernel(beta)
    b = sum(beta)
    out = {}
    for j in range(1, jmax + 1):
        out[j] = [sum(stirling2(j, r) * K(k, r) for r in range(1, j + 1)) for k in range(b + j + 1)]
    return out

def scan(betas, jmax, label):
    t = time.time(); bad = []; n = 0
    for beta in betas:
        for j, row in rows(beta, jmax).items():
            n += 1
            f = lc_fail(row)
            if f or not unimodal(row):
                bad.append((beta, j, f))
    print(label, "rows:", n, "failures:", bad[:10], "sec", round(time.time() - t, 1), flush=True)

mode = sys.argv[1]
if mode == "small":
    scan([p for n in range(1, 9) for p in partitions(n)], 6, "all cores mass<=8, j<=6")
    scan([(a,) for a in range(1, 13)], 8, "one-colour a<=12, j<=8")
    scan([(a,) for a in range(13, 41)], 12, "one-colour 13<=a<=40, j<=12")
    scan([p for n in range(9, 13) for p in partitions(n)], 3, "all cores mass 9..12, j<=3")
elif mode == "obstr":
    scan([(a, b) for a in range(4, 26) for b in range(4, a + 1)], 3, "(a,b,1^j), 4<=b<=a<=25, j<=3")
    scan([(a, b, c) for a in range(4, 11) for b in range(4, a + 1) for c in range(4, b + 1)], 2, "(a,b,c,1^j), 4<=c<=b<=a<=10, j<=2")
elif mode == "beyond":
    scan([p for n in range(13, 17) for p in partitions(n) if len(p) <= 3], 2, "cores mass 13..16 (<=3 colours), j<=2")
    scan([p for n in range(13, 15) for p in partitions(n) if len(p) >= 4 and p[-1] >= 2], 1, "cores mass 13..14 (>=4 colours, parts>=2), j=1")
