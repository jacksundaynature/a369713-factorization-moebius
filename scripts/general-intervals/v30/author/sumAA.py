import json
from collections import Counter
D=[json.loads(l) for f in('AA_0.jsonl','AA_1.jsonl') for l in open(f)]
print('comparisons',len(D),'distinct',len({(d['rec'],d['key']) for d in D}),'distinct pairs of presentations',len({json.dumps(d['W']) for d in D}),'capped',sum(d['cap'] for d in D),'maps',sum(d['isos'] for d in D));c=Counter()
for d in D:c.update(d['c'])
print(dict(c))
for k,v in Counter(tuple(sorted(d['c'])) for d in D).most_common(): print(v,k)
for d in D:
    if 'none' in d['c'] or 'R only' in d['c']: print(d['fam'],d['c'],d['cap'],d['W'])
