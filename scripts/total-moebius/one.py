import sys, time, json, core
lam = tuple(int(x) for x in sys.argv[1].split(','))
t=time.time(); M = core.total_mu(lam)
print(json.dumps({"n": sum(lam), "shape": lam, "M": M, "sec": round(time.time()-t,1)}), flush=True)
