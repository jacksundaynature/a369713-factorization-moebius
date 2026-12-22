"""Finite checks for the exact rank-by-rank extension obstruction."""
from examples import *

def lc_classes(p,rank):
    out=defaultdict(list)
    for z,r in enumerate(p['ranks']):
        if r==rank:out[frozenset(p['lo'][z])].append(z)
    return out

def seeds(p):
    # This routine is deliberately restricted to the examples without twins.
    atoms=[i for i,r in enumerate(p['ranks']) if r==1]
    rows=[]
    for v,(center,outer,ks) in p['details'].items():
        for a in outer:
            if a==p['marks'][v]:continue
            f={0:0,**{x:x for x in atoms}};m=p['marks'][v];f[a],f[m]=m,a
            first=None
            for r in range(2,max(p['ranks'])+1):
                cl=lc_classes(p,r)
                assert all(len(xs)==1 for xs in cl.values())
                for low,xs in cl.items():
                    target=frozenset(f[z] for z in low)
                    if len(cl.get(target,[]))!=len(xs):first=r;break
                    f[xs[0]]=cl[target][0]
                if first:break
            rows.append({'swap':(m,a),'first_failed_rank':first})
    return rows

def main():
    n=0;maxmult=0
    for b in range(6,11):
        for t in pickle.load(open(f'out/types5-{b}.pkl','rb')):
            p=build(t)
            for r in range(2,6):
                cl=lc_classes(p,r)
                assert all(len(xs)<=2 for xs in cl.values())
                n+=len(cl);maxmult=max(maxmult,max(map(len,cl.values()),default=0))
    rigid=numeric((1,3,3,3,3,5),(9,9))
    assert len(rigid['lo'])==14 and len(rigid['marks'])==1
    assert len(list(maps(rigid,rigid)))==2
    mark=next(iter(rigid['marks'].values()))
    assert all(f[mark]==mark for f in maps(rigid,rigid))
    out={'lower_cover_classes_checked':n,'maximum_multiplicity':maxmult,'rigid_14':{'ranks':dict(Counter(rigid['ranks'])),'failed_seeds':seeds(rigid)}}
    # Compare the three smallest illustrative intervals, including all simple up-sets.
    cases=[]
    for w,y in [((1,3,3,3,5),(6,9)),((1,3,3,3,3,5),(9,9)),((1,1,3,3,3,3,5),(4,6,9)),((1,3,3,3,3,3,3,5),(6,9,9))]:
        p=numeric(w,y);aa=list(maps(p,p))
        cases.append({'W':w,'y':y,'elements':len(p['lo']),'ranks':dict(Counter(p['ranks'])),'marks':p['marks'],'automorphisms':len(aa),'mark_orbit':sorted({f[next(iter(p['marks'].values()))] for f in aa}),'simple_groups':sorted(g for f in p['ds'] if len(f)==1 for g in f)})
    out['examples']=cases
    with open('out/propagation.json','w') as f:json.dump(out,f,indent=2)
    print(json.dumps(out,indent=2))

if __name__=='__main__': main()
