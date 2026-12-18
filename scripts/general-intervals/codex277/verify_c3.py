import json,time
from engine import Pair
seen=set();counts=0;large=0;t=time.monotonic()
for name in ['mutations-277-200','mutations-278-4000','c3-family-279-6000','structured','c3-enriched']:
 for r in json.load(open(name+'.json'))['c3examples']:
  key=(tuple(r['w']),tuple(r['y']),tuple(r['g']))
  if key in seen:continue
  seen.add(key);p=Pair(r['w'],r['y'])
  assert p.reduced and p.sumfree
  assert p.conditions(tuple(r['g']))==(True,True,False)
  assert len(p.realizations)==r['rho']
  assert len(p.replace(tuple(r['g'])).realizations)==r['new_rho']
  counts+=1;large+=r['rho']>=3
print(json.dumps(dict(distinct_C3_failure_instances=counts,with_rho_ge_3=large,elapsed_seconds=round(time.monotonic()-t,3))))
