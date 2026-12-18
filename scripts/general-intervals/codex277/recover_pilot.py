import json,time
from collections import Counter
from search import mutations,normalized
from engine import Pair,Limit
from structured import cheap
start=time.monotonic();d=json.load(open('mutations-277-200.json'));known={(tuple(r['w']),tuple(r['y'])) for r in d['records']};seen=set();records=[];ct=Counter()
for name,w,y in mutations(277,200):
 w,y=normalized(w,y)
 if (w,y) in known or (w,y) in seen:continue
 seen.add((w,y));p=Pair(w,y)
 if not p.reduced or not p.sumfree:continue
 po=p.poset(250000);p.families(3000000);fp=p.fiber_profile()
 records.append(dict(name=name,w=w,y=y,rho=len(p.realizations),profile=po.profile,D=len(p.families()),fibers=fp));ct['fully_recovered']=len(records)
out=dict(counts=dict(ct),records=records,elapsed_seconds=round(time.monotonic()-start,3));json.dump(out,open('pilot-recovered.json','w'));print(json.dumps({k:v for k,v in out.items() if k!='records'}))
