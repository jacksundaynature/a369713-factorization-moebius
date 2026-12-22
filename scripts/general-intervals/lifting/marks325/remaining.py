"""Measure the unresolved orbit configurations and retain small witnesses."""
from audit import *

def analyze(paths):
    counts=Counter(); examples={}; hist=Counter(); witnesses=[]
    for path in paths:
        for t in pickle.load(open(path,'rb')):
            p=build(t)
            if not p['marks']:continue
            autos=list(maps(p,p)); fixed=[f for f in autos if all(f[v]==v for v in p['marks'])]
            for v,(a,bs,ks) in p['details'].items():
                mark=p['marks'][v]
                ats=set(bs)|{a}
                shields=[s for s in range(len(p['lo'])) if p['ranks'][s]==3 and {b for b in p['down'][s] if p['ranks'][b]==1}==ats and sorted(len(p['lo'][z]) for z in p['down'][s] if p['ranks'][z]==2)==[2,2,2,2,3]]
                orb={f[mark] for f in fixed};hist[(bool(shields),len(orb))]+=1
                if not shields and len(orb)<3:
                    key=(len(p['lo']),t)
                    old=examples.get(len(orb))
                    if old is None or key<(old[0],old[1]):examples[len(orb)]=(len(p['lo']),t,v,sorted(orb),bs)
            # The group image on marked tops is already achieved by marked autos.
            tops=sorted(p['marks'])
            allacts={tuple(f[v] for v in tops) for f in autos}
            goodacts={tuple(f[v] for v in tops) for f in autos if good(p,f)}
            assert allacts==goodacts
            counts['top_action_surjectivity_tests']+=1
    out={'counts':dict(counts),'hist':[[list(k),v] for k,v in sorted(hist.items())], 'smallest_unshielded_examples':{str(k):v for k,v in examples.items()}}
    print(json.dumps(out,indent=2),flush=True)
    return out

if __name__=='__main__':
    out=analyze(sys.argv[1:])
    with open('out/remaining.json','w') as f:json.dump(out,f,indent=2)
