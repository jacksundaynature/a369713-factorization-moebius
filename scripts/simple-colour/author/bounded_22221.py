"""Compute all but one explicitly deferred interval; 3 minute hard alarm."""
import signal, resource
from topology import *
signal.alarm(180)
start=time.monotonic();shape=(2,2,2,2,1);P=Poset(bottom(shape))
q=P.idx[canon(((0,0,0,0,1),(2,2,2,2,0)))]
print('start',P.N,'deferred',q,flush=True)
memo,bad,stats,hist=interval_homologies(P,skip_pairs={(0,q)})
out={'shape':shape,'nodes':P.N,'intervals':len(memo),'bad':bad,'methods':dict(stats),'ranks':dict(hist),'full_homology':memo[0,P.top],'deferred':[{'lower':P.p[0],'upper':P.p[q],'reason':'largest unpointed residual'}],'seconds':time.monotonic()-start,'maxrss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'raw_stats':dict(RAW_STATS)}
open('bounded_22221.json','w').write(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['bad','deferred']}),'bad_count',len(bad),flush=True)
