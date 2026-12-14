from audit195 import *
import hashlib

def read(name):return json.loads((ROOT/name).read_text())

all_rows=[]
for shape,suffix in [((2,),''),((2,2),''),((2,2,2),''),((2,2,2,2),''),((2,2,1),''),((2,2,2,1),''),
                     ((14,),''),((8,3),'_morse'),((3,3,3),''),((4,4),''),((4,2,2),'')]:
    label=''.join(map(str,shape));data=read('all_'+label+suffix+'.json');P=Poset(shape)
    assert data['elements']==P.n
    records=[json.loads(s) for s in (ROOT/('records_'+label+suffix+'.jsonl')).read_text().splitlines()]
    expected={(i,j) for i in range(P.n) for j in bits(P.up[i])}
    assert len(records)==data['intervals']==len(expected)
    assert {(r['u'],r['v']) for r in records}==expected
    bad=0;whole=None
    for r in records:
        dim=len(P.p[r['u']])-len(P.p[r['v']])-2;assert dim==r['dimension']
        e=sum((-1)**int(k)*g['free'] for k,g in r['homology'].items()); assert e==r['mu']
        lower=[g for k,g in r['homology'].items() if int(k)<dim]
        assert all(g['free']==0 and all(t==2 for t in g['torsion']) for g in lower)
        bad+=bool(lower)
        if r['u']==0 and r['v']==P.n-1:whole=r['homology']
    assert bad==len(data['bad_integral'])
    all_rows.append({'shape':shape,'elements':P.n,'intervals':len(records),'integrally_bad':bad,'whole':whole})

mod=[json.loads(s) for s in (ROOT/'records_83_mod.jsonl').read_text().splitlines()]
exact=[json.loads(s) for s in (ROOT/'records_83_morse.jsonl').read_text().splitlines()]
assert len(mod)==len(exact)==19377
for a,b in zip(mod,exact):
    assert (a['u'],a['v'])==(b['u'],b['v'])
    af={k:g['free'] for k,g in a['homology'].items() if g['free']}
    bf={k:g['free'] for k,g in b['homology'].items() if g['free']}
    assert af==bf

graph=read('graph_results.json');assert sum(r['weak_intervals'] for r in graph)==26178
assert sum(r['assignments'] for r in graph)==52032
assert sum(r['ordered_assignment_pairs_covered'] for r in graph)==185658
sq=read('squarefree_results.json');assert sum(r['squarefree_endpoints'] for r in sq)==158
assert sum(r['proper_fibres'] for r in sq)==2009
comp=[read('comparison'+str(m)+'.json') for m in (2,3,4)]
assert sum(r['intervals'] for r in comp)==279
assert sum(r['interval_kernel_cells'] for r in comp)==27034
assert read('links_results.json')['total']==413

expected_witnesses={'15':{'3':1,'4':23},'92':{'0':1,'1':2},'54':{'5':1,'6':14},'522':{'5':6,'6':84},'432':{'5':1,'6':143}}
for label,groups in expected_witnesses.items():
    r=read('witness'+label+'.json');actual=r['homology']['groups']
    assert {d:g['free'] for d,g in actual.items()}==groups
    assert all(not g['torsion'] for g in actual.values())

pending=[]
if (ROOT/'witness3222_links.json').exists():
    r=read('witness3222_links.json'); h=r['homology']['groups']
    assert {d:g['free'] for d,g in h.items()}=={'5':9,'6':840}
    assert all(not g['torsion'] for g in h.values())
    assert r['top_boundary_rank']==346290 and r['degree5_boundary_rank']==543645
    assert r['top_two_boundaries_nonunit_factors']==[]
    assert len(r['links'])==9
    for link in r['links']:
        assert all(int(d)>=link['dimension']-1 for d in link['homology']['groups'])
    full=read('morse3222_0.json')
    assert full['homology']['groups']==h
    assert full['homology']['euler']==831
else:pending.append('integral witness (3,2,2,2)')

out={'status':'PASS' if not pending else 'PARTIAL','pending':pending,'all_interval_audits':all_rows,
     'graph_weak_intervals':26178,'comparison_intervals':279,'unique_link_fibres':413,'modular_crosschecks':19377,
     'witnesses_verified':list(expected_witnesses)+([] if pending else ['3222']),
     'optional_not_reproduced':['all intervals for m=5','full integral homology of the m=6 double-block interval']}
out['hashes']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.iterdir() if p.suffix in ('.py','.json') and p.name!='verification195.json'}
(ROOT/'verification195.json').write_text(json.dumps(out,indent=2));print(json.dumps({k:v for k,v in out.items() if k!='hashes'},indent=2))
