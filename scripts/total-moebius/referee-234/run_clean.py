#!/usr/bin/env python3
"""M(lambda) for shapes with all parts >= 2 and >= 2 colours, mass in [lo,hi]; per-shape timeout skip by order."""
import sys, time, json
from mob import M
from run_all import partitions
lo, hi = int(sys.argv[1]), int(sys.argv[2])
out = open(sys.argv[3], "a")
for n in range(lo, hi + 1):
    for lam in sorted(partitions(n), key=len):
        if min(lam) < 2 or len(lam) < 2:
            continue
        t = time.time()
        m = M(lam)
        out.write(json.dumps({"lam": list(lam), "M": m, "sec": round(time.time() - t, 2)}) + "\n"); out.flush()
        print(n, lam, m, round(time.time() - t, 2), flush=True)
