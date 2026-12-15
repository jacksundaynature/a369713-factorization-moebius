import sys, time, json, core
from partitions import partitions
lo, hi = int(sys.argv[1]), int(sys.argv[2])
solvers = {}
out = open(sys.argv[3], 'a')
for n in range(lo, hi+1):
    shapes = [l for l in partitions(n) if min(l) >= 2]
    shapes.sort(key=len)
    for lam in shapes:
        d = len(lam)
        S = solvers.setdefault(d, core.Solver(d))
        t = time.time()
        M = 0 if d == 1 else S.W((lam,))
        rec = {"n": n, "shape": lam, "M": M, "sec": round(time.time()-t, 2), "wsize": len(S.w)}
        out.write(json.dumps(rec) + "\n"); out.flush()
        print(rec, flush=True)
