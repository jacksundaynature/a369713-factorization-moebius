"""Small explicit rank-five counterexamples, checked from the definitions."""
import sys,json
sys.path.insert(0,'prev')
from engine import Pair,Poset,isomorphism,subsets
from rank5_classify import splits,inverse_candidates,graphkey
from rank5_enum import signature
from rank5_unresolved import diagram
from relations import decorated
from itertools import product,combinations
from collections import defaultdict

def grid(sizes):
    ns=list(product(*(range(s) for s in sizes)));ix={z:i for i,z in enumerate(ns)}
    ds=[]
    for z in ns:
        ds.append({ix[z[:j]+(v-1,)+z[j+1:]] for j,v in enumerate(z) if v})
    return Poset(ns,ds,[sum(z) for z in ns])

X=grid((3,2,2,2));Y=grid((2,2,2,2,2))
items=[
 ('A9','A',(1,1,3,3,4,7,7,9,9),(6,10,10,18)),
 ('A10','A',(1,3,3,5,7,7,9,9,13,13),(6,14,16,16,18)),
 ('B9a','B',(1,1,3,3,4,7,8,8,10),(6,11,11,17)),
 ('B9b','B',(2,3,4,4,6,6,6,7,7),(8,9,10,18)),
 ('B10','B',(1,3,3,5,5,7,7,9,9,11),(6,8,14,14,18)),
 ('C9','C',(1,2,3,3,5,7,7,8,8),(6,9,10,19)),
 ('C10','C',(1,3,3,5,5,7,7,9,9,11),(6,8,12,16,18)),
]
out=[];ps=[]
for name,cl,w,y in items:
    p=Pair(w,y);ps.append(p);assert p.rank==5 and p.reduced and p.sumfree
    assert len(p.realizations)==2
    fibers=defaultdict(list)
    for f in p.families():fibers[p.evaluate(f)].append(f)
    assert all(len(fs)==(2 if z==p.y else 1) for z,fs in fibers.items())
    branches=[];ms=[]
    for r in p.realizations:
        b=Pair(w,y);b._realizations=(r,);ms.append(b.groups)
        assert len(b.families())==len(b.poset().nodes)
        shape='X' if isomorphism(b.poset(),X) is not None else 'Y'
        assert isomorphism(b.poset(),X if shape=='X' else Y) is not None
        branches.append(shape)
    assert not(ms[0]&ms[1])
    assert sorted(branches)=={'A':['X','X'],'B':['X','Y'],'C':['Y','Y']}[cl]
    assert not list(splits(p)) and not list(inverse_candidates(p))
    triples=sorted(len({h for h in subsets(g,2) if len(h)==2}) for g in p.groups if len(g)==3)
    row=dict(name=name,case=cl,w=p.w,y=p.y,realizations=p.realizations,profile=p.poset().profile,D=len(p.families()),M=len(p.groups),rho=2,branches=branches,triple_atom_counts=triples,conditions=[(g,p.conditions(g)) for g in p.candidates()],key=signature(p))
    out.append(row);print('COUNTEREXAMPLE',json.dumps({k:v for k,v in row.items() if k!='key'}))
checks=[]
for a,b in combinations(range(len(ps)),2):
    if items[a][1]!=items[b][1]:continue
    p,q=ps[a],ps[b];mp=isomorphism(p.poset(),q.poset());assert mp is not None
    assert isomorphism(decorated(p),decorated(q)) is None
    assert isomorphism(diagram(p),diagram(q)) is not None
    row=dict(first=items[a][0],second=items[b][0],isomorphism=mp,element_map=[(p.poset().nodes[i],q.poset().nodes[j]) for i,j in enumerate(mp)])
    checks.append(row);print('COUNTEREXAMPLE_ISOMORPHISM',row['first'],row['second'],'NO_LOCAL_GLUING','QUOTIENT_DIAGRAMS_ISOMORPHIC')
with open('small-counterexamples.json','w') as f:json.dump(dict(records=out,checks=checks),f)
print('COUNTEREXAMPLES_PASS',len(out),len(checks))
