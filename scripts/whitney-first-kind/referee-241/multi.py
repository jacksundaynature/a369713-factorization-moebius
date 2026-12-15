import sys, json, time, resource
from whit import whitney, mu, refinements
for s in sys.argv[1:]:
    lam=tuple(int(c) for c in s.split(","))
    t=time.time(); w=whitney(lam)
    print(json.dumps({"shape":list(lam),"w":w}), round(time.time()-t), "s rss_MB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20, flush=True)
    mu.cache_clear(); refinements.cache_clear()
