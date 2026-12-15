#!/usr/bin/env python3
"""Compute M(lambda) for every partition lambda with |lambda| <= N (default 8)."""
import sys, time, json
from math import factorial
from mob import M


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    out = open(sys.argv[2] if len(sys.argv) > 2 else "M_all.jsonl", "w")
    for n in range(2, N + 1):
        for lam in partitions(n):
            t = time.time()
            m = M(lam)
            out.write(json.dumps({"lam": list(lam), "M": m, "sec": round(time.time() - t, 2)}) + "\n")
            out.flush()
            print(n, lam, m, round(time.time() - t, 2), flush=True)

