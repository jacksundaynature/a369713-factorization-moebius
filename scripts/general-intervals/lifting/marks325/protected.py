"""Test rank-four witnesses for intrinsically preserved marks in every rank-five type."""
from examples import *

def lower(p,x):
    ns=sorted(p['down'][x]);ix={a:i for i,a in enumerate(ns)}
    lo=[{ix[b] for b in p['lo'][a]} for a in ns]
    up=[set() for _ in ns]
    for a,L in enumerate(lo):
        for b in L:up[b].add(a)
    return dict(lo=lo,up=up,ranks=[p['ranks'][a] for a in ns],marks={ix[v]:ix[m] for v,m in p['marks'].items() if v in ix})

def main():
    specs=[((1,1,1,3,3,3,5),(2,6,9)),((1,2,5,5,5,8,12),(10,13,15)),((1,1,3,3,3,5,7),(6,8,9)),((1,1,3,3,3,3,5),(4,6,9)),((1,3,3,3,3,3,5),(6,6,9))]
    exc=[numeric(w,y) for w,y in specs]
    counts=Counter(); buckets=defaultdict(list)
    for b in range(6,11):
        for t in pickle.load(open(f'out/types5-{b}.pkl','rb')):
            p=build(t)
            if not p['marks']:continue
            protected=set()
            for x,r in enumerate(p['ranks']):
                if r!=4:continue
                vs=set(p['marks'])&p['down'][x]
                if not vs:continue
                a=lower(p,x)
                exceptional=any(next(maps(a,q),None) is not None for q in exc)
                autos=list(maps(a,a))
                if not exceptional:
                    assert all(good(a,f) for f in autos)
                    protected.update(vs)
                counts['rank4_witnesses_tested']+=1
            counts['marked_points']+=len(p['marks']);counts['protected_points']+=len(protected)
            counts['all_points_protected_types']+=protected==set(p['marks'])
            key=(len(p['lo']),tuple(sorted(colors(p))))
            for q in buckets[key]:
                f=next(maps(p,q),None)
                if f is None:continue
                for f in maps(p,q):
                    assert all(f[p['marks'][v]]==q['marks'][f[v]] for v in protected)
                    counts['cross_isomorphisms_tested']+=1
                break
            else:buckets[key].append(p)
    with open('out/protected.json','w') as f:json.dump(counts,f,indent=2)
    print(json.dumps(counts,indent=2))

if __name__=='__main__':main()
