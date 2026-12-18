import json,time
from collections import Counter
from engine import Pair,Limit,partitions,subsets
ct=Counter();t=time.monotonic()
for r in json.load(open('cap-audit.json'))['records']:
 try:
  p=Pair(r['w'],r['y']);p.poset(8000)
  ct['not_above_element_cap']+=1
 except Limit as ex:
  assert str(ex)=='element cap';ct['proved_more_than_8000_elements']+=1
 partitions.cache_clear();subsets.cache_clear()
print(json.dumps(dict(counts=dict(ct),elapsed_seconds=round(time.monotonic()-t,3))))
assert ct['not_above_element_cap']==0
