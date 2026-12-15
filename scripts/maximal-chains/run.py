import sys, time, json, resource
from core import Shape, partitions
mode=sys.argv[1]; n=int(sys.argv[2]); out=open(sys.argv[3],'a')
for lam in partitions(n):
    t=time.time(); S=Shape(lam)
    rec={'lam':lam,'n':n}
    rec['C']=S.C(S.bottom); rec['N_C']=len(S._C)
    if mode=='Z':
        rec['b']=S.chain_counts(); rec['N']=S.n_elements()
    rec['sec']=round(time.time()-t,1)
    rec['maxrss_MB']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(rec['lam'],rec['C'],rec['sec'],rec['maxrss_MB'],flush=True)
