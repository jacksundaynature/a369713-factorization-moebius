"""Classify a scalar reduced sum-free pair, or list, of total rank at most three.
Usage: python3 classify.py --w 1,1,3,3,5 --y 6,7
       python3 classify.py --list '[[[1,1,1],[3]],[[2,3],[5]]]'
Run relations.py once first; rank3-census.json is the finite certificate.
"""
import argparse,json
from collections import Counter
from engine import Pair

def relation_key(p):
    vals=sorted(set(p.w));mp={v:i for i,v in enumerate(vals)}
    return (tuple(Counter(p.w)[v] for v in vals),tuple(sorted(tuple(sorted(tuple(mp[x] for x in g) for g in r)) for r in p.realizations)))

def freeze(x):return tuple(map(freeze,x)) if isinstance(x,list) else x

def combine(pairs):
    w=();y=();scale=1
    for p in pairs:
        w+=tuple(scale*x for x in p.w);y+=tuple(scale*x for x in p.y)
        scale=sum(w)+1
    return Pair(w,y)

def classify(p,data=None):
    if not 1<=p.rank<=3 or not p.reduced or not p.sumfree:raise ValueError('requires a nonempty reduced sum-free pair of rank 1, 2 or 3')
    if data is None:
        with open('rank3-census.json') as f:data=json.load(f)
    recs=data['records'];key=relation_key(p)
    match=next((r for r in recs if freeze(r['key'])==key),None)
    if match is None:raise AssertionError('complete census is missing this relation type')
    comp=match['component']
    canonical=min((r for r in recs if r['component']==comp),key=lambda r:(len(r['w']),max(r['w']),r['w'],r['y']))
    return dict(rank=p.rank,realizations=len(p.realizations),isomorphism_class=match['iso'],tilde_class=comp,canonical_w=canonical['w'],canonical_y=canonical['y'])

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--w');ap.add_argument('--y');ap.add_argument('--list');a=ap.parse_args()
    if a.list:p=combine([Pair(w,y) for w,y in json.loads(a.list)])
    else:p=Pair(tuple(map(int,a.w.split(','))),tuple(map(int,a.y.split(','))))
    print(json.dumps(classify(p),sort_keys=True))
