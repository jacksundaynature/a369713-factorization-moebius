"""A small representative of the class missed by the 1..12 cross-check."""
import json,sys,os,time
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'prev'))
from engine import Pair,isomorphism
from itertools import combinations
start=time.monotonic();data=json.load(open('rank4-census.json'));bounded=json.load(open('crosscheck-1-12.json'))
missing={r['iso'] for r in data['records']}-{int(c) for c in bounded['small_reps']}
assert len(missing)==1
cl=next(iter(missing));r=next(r for r in data['records'] if r['iso']==cl);target=Pair(r['w'],r['y'])
for hi in range(13,22):
    for s in range(3,2*hi):
        pairs=[(a,s-a) for a in range(1,hi+1) if a<s-a<=hi]
        for cs in combinations(pairs,3):
            w=tuple(sorted(v for c in cs for v in c))
            if max(w)!=hi:continue
            p=Pair(w,(s,2*s))
            if not p.reduced or not p.sumfree:continue
            if p.poset().profile!=target.poset().profile:continue
            if isomorphism(p.poset(),target.poset()) is None:continue
            out=dict(w=w,y=p.y,rho=len(p.realizations),D=len(p.families()),profile=p.poset().profile,realizations=p.realizations,iso=cl,elapsed=round(time.monotonic()-start,3))
            json.dump(out,open('missing-class-example.json','w'));print('MISSING_CLASS_EXAMPLE',json.dumps(out));sys.exit(0)
raise AssertionError('no example up to 21')
