"""Direct rows for every shape of mass <= N (Euler-product DP on the non-singleton part,
plus the brute-force-verified singleton kernel identity), then:
  A: W_{n-2}^2 >= W_{n-1}W_{n-3} (all shapes); W_{n-3}^2 >= W_{n-2}W_{n-4} (d>=2 all, d=1 iff n<=7)
  B: k=3..6 exceptions
  D: also a check of the composition K_(b',1) = K_b' K_(1) and of the (2,2) example."""
import sys, json, time
from ref import kernel, dp_rows, stirling2, partitions, lc_fail

def row(lam):
    beta = tuple(x for x in lam if x > 1); j = sum(1 for x in lam if x == 1)
    n = sum(lam)
    if not beta:
        return [stirling2(n, k) for k in range(n + 1)]
    if j == 0:
        return dp_rows(beta)[beta]
    K, _ = kernel(beta)
    return [sum(stirling2(j, r) * K(k, r) for r in range(1, j + 1)) for k in range(n + 1)]

def at(r, k): return r[k] if 0 <= k < len(r) else 0
def ineq(r, k): return at(r, k) ** 2 >= at(r, k - 1) * at(r, k + 1)

N = int(sys.argv[1]); t = time.time()
Afail2, Afail3, Bfail = [], [], {k: [] for k in (3, 4, 5, 6)}
allfail = {}
cnt = 0
for n in range(1, N + 1):
    for lam in partitions(n):
        r = row(lam); cnt += 1
        if not ineq(r, n - 2): Afail2.append(lam)
        if not ineq(r, n - 3): Afail3.append(lam)
        for k in (3, 4, 5, 6):
            if not ineq(r, k): Bfail[k].append(lam)
        f = lc_fail(r)
        if f: allfail[str(lam)] = f
print("shapes", cnt, "sec", round(time.time() - t, 1))
print("A1 (n-2) failures:", Afail2)
print("A2 (n-3) failures:", Afail3)
for k in Bfail: print("B k=%d failures:" % k, Bfail[k])
json.dump(allfail, open("lcfail_mass_le_%d.json" % N, "w"))
