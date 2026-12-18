"""Complete the sole size-capped sample in the 10,000-draw search."""
from attack import *
import random
rng=random.Random(276);out=[]
for t in range(7451):
    n=rng.randrange(8,13);w=tuple(sorted(rng.randrange(11,21) for _ in range(n)))
    shuffled=list(w);rng.shuffle(shuffled)
    shape=([3,3]+[2]*((n-6)//2)) if n%2==0 else ([3]+[2]*((n-3)//2))
    gs=[];off=0
    for size in shape:gs.append(tuple(sorted(shuffled[off:off+size])));off+=size
    y=value(gs)
    if t<7401:continue
    p=interval(w,y,cap=6000)
    assert p is not None
    if len(p['zs'])>2500:
        row={'draw':t+1,'w':w,'y':y,'elements':len(p['zs']),'raw_families':len(p['fams']),'realizations':len(p['rs'])}
        assert all(sum(g) not in w for g in group_set(p['rs']))
        out.append(row);print('OUTLIER',json.dumps(row),flush=True)
last=[line for line in open('random_10000.log') if line.startswith('FINAL ')][-1]
data=json.loads(last[6:]);c=data['counts']
assert c.get('raw_cap_skips',0)==0 and c['poset_cap_skips']==len(out)==1
# Every retained sample has at most 2500 elements, so this is a new isomorphism class.
summary={'distinct_pairs_completed':c['tested']+1,'isomorphism_classes_completed':c['classes']+1,'isomorphic_to_representative':c['isomorphic_to_representative'],'outliers':out}
assert summary['distinct_pairs_completed']==c['distinct_pairs']
print('COMPLETED_RANDOM',json.dumps(summary),flush=True)
with open('random_completed.json','w') as f:json.dump(summary,f,indent=2)
