"""Audit omitted large posets: compare every capped pair with different rho."""
from search import mutations,normalized
from structured import cheap,local_low
from engine import Pair,isomorphism,Limit,partitions,subsets
from collections import Counter,defaultdict
import json,time,resource,signal

def main():
 start=time.monotonic();data=json.load(open('mutations-278-4000.json'))
 full={(tuple(r['w']),tuple(r['y'])) for r in data['records']};seen=set();caps=[];groups=defaultdict(list);ct=Counter();tests=[]
 for name,w,y in mutations(278,4000):
  w,y=normalized(w,y)
  if (w,y) in full or (w,y) in seen:continue
  seen.add((w,y));p=Pair(w,y)
  if not p.reduced or not p.sumfree:continue
  key=cheap(p);rho=len(p.realizations);rec=dict(name=name,w=w,y=y,rho=rho,cheap=key)
  ct['capped_intervals_recovered']+=1
  for other in groups[key]:
   if rho==other['rho']:continue
   ct['equal_cheap_different_rho_pairs']+=1
   op=Pair(other['w'],other['y'])
   try:
    a=p.poset(500000);b=op.poset(500000);m=isomorphism(a,b)
    ct['actual_isomorphism_tests']+=1;ct['hits']+=m is not None
    tests.append((name,other['name'],len(a.nodes),len(b.nodes),m is not None))
   except Limit:ct['unresolved_pairs']+=1;tests.append((name,other['name'],'cap'))
  groups[key].append(rec);caps.append(rec);local_low.cache_clear();partitions.cache_clear();subsets.cache_clear()
 out=dict(counts=dict(ct),records=caps,tests=tests,elapsed_seconds=round(time.monotonic()-start,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
 json.dump(out,open('cap-audit.json','w'));print(json.dumps({k:v for k,v in out.items() if k!='records'}))
if __name__=='__main__':
 signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
 main()
