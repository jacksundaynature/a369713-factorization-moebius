import sys, time, json
from symb import certify
from scan_wy import partitions
N1, N2 = int(sys.argv[1]), int(sys.argv[2])
out = open(sys.argv[3], 'a')
for n in range(N1, N2+1):
    for beta in partitions(n):
        t = time.time()
        res = certify(beta)
        rec = {"beta": beta, "result": str(res), "sec": round(time.time()-t, 2)}
        out.write(json.dumps(rec) + "\n"); out.flush()
        if res[0] is None: print("FAIL", rec, flush=True)
    print("done mass", n, flush=True)
