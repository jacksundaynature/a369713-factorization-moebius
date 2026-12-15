import json, time, sys
from mob import M
from run_all import partitions
out = open("M_13.jsonl", "a")
shapes = [l for l in partitions(13) if min(l) >= 2 and 2 <= len(l) <= 5]
shapes.sort(key=len)
for lam in shapes:
    t = time.time(); m = M(lam)
    out.write(json.dumps({"lam": list(lam), "M": m, "sec": round(time.time()-t, 1)}) + "\n"); out.flush()
    print(lam, m, round(time.time()-t, 1), flush=True)
