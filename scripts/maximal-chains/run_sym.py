import sys, time, json, resource
from core_sym import ShapeSym
from core import partitions
mode=sys.argv[1]; out=open(sys.argv[2],'a')
lams=[tuple(int(t) for t in a.split(',')) for a in sys.argv[3:]]
for lam in lams:
    t=time.time(); S=ShapeSym(lam)
    rec={'lam':lam,'n':sum(lam)}
    rec['C']=S.C(S.bottom)
    if mode=='Z': rec['b']=S.chain_counts()
    rec['sec']=round(time.time()-t,1)
    rec['maxrss_MB']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(rec['lam'],rec['C'],rec['sec'],rec['maxrss_MB'],flush=True)
