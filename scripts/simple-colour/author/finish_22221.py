"""Finish all intervals after repairing the sparse unit-pivot queue."""
import signal,resource
signal.alarm(180)
from topology import *
out=run((2,2,2,2,1),0)
out['raw_stats']=dict(RAW_STATS)
out['maxrss_bytes']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
open('intervals_22221.jsonl','w').write(json.dumps(out)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='bad'}),'bad_count',len(out['bad']),flush=True)
