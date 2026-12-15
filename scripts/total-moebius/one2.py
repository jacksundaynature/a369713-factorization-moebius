import sys, time, json, core2
lam = tuple(int(x) for x in sys.argv[1].split(','))
t=time.time(); M = core2.total_mu(lam)
print(json.dumps({"n": sum(lam), "shape": lam, "M": M, "sec": round(time.time()-t,1), "impl": "core2"}), flush=True)
