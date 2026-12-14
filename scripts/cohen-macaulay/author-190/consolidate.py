"""Check coverage, theorem lists, coefficient conclusions, and retained evidence."""
import sys,json,glob,hashlib
sys.dont_write_bytecode=True
sys.path.insert(0,'../REQ-183')
from topology import intparts
def contains(s,t):return len(s)>=len(t) and all(x>=y for x,y in zip(s,t))
BZ=[(15,),(8,2),(4,4),(4,2,2),(2,2,2,2)]
BQ=[(15,),(9,2),(5,4),(5,2,2),(4,3,2),(3,2,2,2)]
D={tuple(d['shape']):d for f in glob.glob('audit_*.json') for d in [json.load(open(f))]}
expected=[s for n in range(2,11) for s in intparts(n) if min(s)>=2]
assert len(expected)==41
assert all(s in D for s in expected),[s for s in expected if s not in D]
table=[]
for s,d in D.items():
    assert (not d['bad'])==(not any(contains(s,b) for b in BZ)),s
    rational_bad=[b for b in d['bad'] if any(int(k)<b['rank']-2 and v[0] for k,v in b['H'].items())]
    assert bool(rational_bad)==any(contains(s,b) for b in BQ),s
    assert set(d['torsion_orders'])<={2},s
    assert sum(d['ranks'].values())==d['intervals']
for n in range(2,11):
    ss=[s for s in expected if sum(s)==n]
    intervals=sum(D[s]['intervals'] for s in ss)
    bad=sum(sum(b.get('multiplicity',1) for b in D[s]['bad']) for s in ss)
    qbad=sum(sum(b.get('multiplicity',1) for b in D[s]['bad'] if any(int(k)<b['rank']-2 and v[0] for k,v in b['H'].items())) for s in ss)
    all_shapes=list(intparts(n))
    zcm=sum(not any(contains(s,b) for b in BZ) for s in all_shapes)
    qcm=sum(not any(contains(s,b) for b in BQ) for s in all_shapes)
    table.append(dict(n=n,cores=len(ss),core_intervals=intervals,core_bad_Z=bad,core_bad_Q=qbad,all_shapes=len(all_shapes),Z_CM=zcm,Q_odd_CM=qcm))
replay=json.load(open('positive_replay.json'))
assert {tuple(d['shape']) for d in replay}=={(14,),(7,3),(3,3,3)}
assert all(not D[tuple(d['shape'])]['bad'] and not D[tuple(d['shape'])]['pi1_unresolved'] for d in replay)
assert json.load(open('plain_8_2.json'))['H']=={'3':[0,[2]],'4':[6,[]]}
assert json.load(open('plain_15.json'))['H']=={'3':[1,[]],'4':[23,[]]}
files=glob.glob('*.py')+glob.glob('*.json')
hashes={f:hashlib.sha256(open(f,'rb').read()).hexdigest() for f in files if f!='verification.json'}
summary=dict(status='PASS',core_shapes=41,core_intervals=sum(t['core_intervals'] for t in table),table=table,positive_maximum_intervals=sum(d['intervals'] for d in replay),independent_order_comparisons=sum(d['comparisons'] for d in json.load(open('independent_order.json'))),inherited_global_shapes=[s for s,d in D.items() if d['methods'].get('inherited_full_homology')],max_completed_audit_seconds=max(d['seconds'] for d in D.values()),max_completed_rss=max(d['peak_rss_bytes'] for d in D.values()),hashes=hashes)
json.dump(summary,open('verification.json','w'),indent=2)
print(json.dumps({k:v for k,v in summary.items() if k!='hashes'},indent=2))
