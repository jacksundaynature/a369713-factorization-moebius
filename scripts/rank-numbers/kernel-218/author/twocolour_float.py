"""All two-colour shapes (a,b), a,b<=N: rank rows in float64 via the Euler product
prod_{v != 0} 1/(1 - t x^v). All arithmetic is addition of nonnegative numbers,
so each entry has relative error <= (number of additions along any path)*eps;
we flag any unimodality/LC comparison whose relative margin is below 1e-8."""
import sys, json, time
import numpy as np
N = int(sys.argv[1])
n = 2*N
dp = np.zeros((N+1, N+1, n+1))
dp[0,0,0] = 1.0
t0 = time.time()
for v1 in range(N+1):
    for v2 in range(N+1):
        if v1 == 0 and v2 == 0: continue
        # multiply by 1/(1 - t x^v): in-place forward recursion along multiples
        mmax = min(N//v1 if v1 else N+1, N//v2 if v2 else N+1)
        for m in range(1, mmax+1):
            a0, b0 = m*v1, m*v2
            # dp[w] += t * dp[w - v] for w with w>=v, processed in order of m:
            # equivalently do slab: rows w with floor index in the m-th layer. Simpler: single pass per v.
            pass
        # single in-place pass: iterating w in increasing lexicographic order works for forward recursion
        # vectorised by layers along direction v
        if v1 > 0:
            for a in range(v1, N+1):
                dp[a, v2:, 1:] += dp[a-v1, :N+1-v2, :-1]
        else:
            for b in range(v2, N+1):
                dp[:, b, 1:] += dp[:, b-v2, :-1]
print("dp time", round(time.time()-t0,1), file=sys.stderr)
res = {"N": N, "shapes": 0, "unimodal_fail": [], "lc_fail": 0, "flag": []}
for a in range(1, N+1):
    for b in range(1, a+1):
        row = dp[a, b, 1:a+b+1]
        res["shapes"] += 1
        # unimodality: find first strict descent, then check no strict ascent after
        d = np.diff(row)
        rel = np.abs(d) / np.maximum(row[1:], row[:-1])
        if np.any(rel < 1e-8):
            res["flag"].append([a, b, "near-tie"])
        desc = np.where(d < 0)[0]
        if len(desc):
            if np.any(d[desc[0]:] > 0):
                res["unimodal_fail"].append([a, b])
        lc = row[1:-1]**2 - row[:-2]*row[2:]
        lcrel = lc / (row[1:-1]**2)
        bad = np.where(lcrel < -1e-8)[0]
        amb = np.where(np.abs(lcrel) <= 1e-8)[0]
        if len(amb): res["flag"].append([a, b, "lc-near", [int(i)+2 for i in amb]])
        if len(bad):
            res["lc_fail"] += 1
            pos = [int(i)+2 for i in bad]
            if not (a >= 4 and b >= 4 and pos == [a+b-1]):
                res.setdefault("lc_unexpected", []).append([a, b, pos])
print(json.dumps(res))
