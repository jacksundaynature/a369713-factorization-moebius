from engine import Pair
from collections import Counter
import json

def free(groups):
 vals=sorted(set(''.join(groups)));base=sum(map(len,groups))+1;mp={v:base**i for i,v in enumerate(vals)}
 r=[tuple(mp[x] for x in g) for g in groups]
 return Pair(tuple(x for g in r for x in g),tuple(map(sum,r)))
ps=[('aaaa',free(['aaaa'])),('aaab',free(['aaab'])),('aabb',free(['aabb'])),('aabc',free(['aabc'])),('abcd',free(['abcd'])),
 ('aaa;bc',free(['aaa','bc'])),('aab;cc',free(['aab','cc'])),('abc;ab',free(['abc','ab'])),('abc;dd',free(['abc','dd'])),('aa;aa;aa',free(['aa','aa','aa'])),
 ('A',Pair((11,12,13,14,16),(25,41))),('B/C',Pair((11,11,12,13,14),(25,36))),('D',Pair((11,12,12,12,13),(24,36))),('E',Pair((11,11,12,12,13),(24,35))),('two-pair-realizations',Pair(tuple(range(11,17)),(25,27,29)))]
rows=[]
for name,p in ps:
 assert p.reduced and p.sumfree
 po=p.poset();sig=(po.profile[1],tuple(sorted(len(po.down[i]) for i,rk in enumerate(po.ranks) if rk==2)))
 row=dict(name=name,w=p.w,y=p.y,rho=len(p.realizations),signature=sig,profile=po.profile)
 rows.append(row);print(json.dumps(row))
assert len({(r['signature'][0],r['signature'][1]) for r in rows})==15
json.dump(rows,open('rank3-table.json','w'))
print('DISTINCT_SIGNATURES',len(rows))
