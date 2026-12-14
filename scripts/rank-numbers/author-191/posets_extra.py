"""Extend exact checks for few-color families; relies on posets_compute."""
import json, resource
from posets_compute import calculate
resource.setrlimit(resource.RLIMIT_CPU,(840,850))
shapes=[(a,b) for n in range(11,18) for b in range(1,n//2+1) for a in [n-b]]
with open('posets_two_color_11_17.jsonl','w') as f:
 for shape in shapes:
  x=calculate(shape);x['peak_rss_bytes']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
  f.write(json.dumps(x)+'\n');f.flush()
  print(shape,x['vertices'],x['width'],x['sperner'],x['whitney_alternates'],x['seconds'],flush=True)
