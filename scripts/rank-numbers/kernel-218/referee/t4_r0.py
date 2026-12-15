"""Test the claim 'with r=0 allowed, (WY) fails exactly when the core row fails LC'."""
from ref import kernel, lc_fail, partitions

def wy0_fails(beta, kmax):
    K, rows = kernel(beta)
    row = rows[tuple(beta)]
    def KK(k, r):
        if r == 0:
            return row[k] if 0 <= k < len(row) else 0
        return K(k, r)
    fails = []
    for k in range(1, kmax + 1):
        for m in range(0, 2 * k + 3):
            tot = 0
            for r in range(m // 2, -1, -1):
                s = m - r
                if r == s:
                    c = KK(k, r) ** 2 - KK(k - 1, r) * KK(k + 1, r)
                else:
                    c = 2 * KK(k, r) * KK(k, s) - KK(k - 1, r) * KK(k + 1, s) - KK(k - 1, s) * KK(k + 1, r)
                tot += c
                if tot < 0:
                    fails.append((k, m, r)); break
    return fails

res = []
for n in range(1, 11):
    for beta in partitions(n):
        f = wy0_fails(beta, 30)
        corefail = bool(lc_fail(kernel(beta)[1][tuple(beta)]))
        res.append((beta, corefail, len(f), f[:2]))
mism = [x for x in res if x[1] != (x[2] > 0)]
print("cores tested:", len(res), " mismatches between 'core row non-LC' and 'WY with r=0 fails':", len(mism))
for x in mism[:20]:
    print(x)
print("core-LC-failing cores:", [x[0] for x in res if x[1]])
