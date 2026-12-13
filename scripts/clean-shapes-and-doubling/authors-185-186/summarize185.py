"""Final coverage, comparison and artifact-integrity checks for this task."""
import hashlib,json
from pathlib import Path
from homology185 import partitions

base=json.load(open('all_n10_verified185.json'))
canon=lambda v:tuple(sorted(v['shape'],reverse=True))
R={canon(v):v for v in base}
expected={tuple(sorted(s,reverse=True)) for n in range(2,11) for s in partitions(n)}
assert set(R)==expected and len(base)==41
for path in ['row4_185.jsonl','row4_large185.jsonl']:
    for v in map(json.loads,open(path)):
        key=canon(v)
        assert key not in R
        R[key]=v
assert all((a,4) in R for a in range(4,18))
for a in range(4,18):
    v=R[(a,4)]
    assert any(int(k)<a+1 and (h['rank'] or h['torsion']) for k,h in v['homology'].items())
    if a>=5:
        assert any(int(k)<a+1 and h['rank'] for k,h in v['homology'].items())
refpath=Path('betti.json  # Krstic data file, Zenodo 10.5281/zenodo.24662811')
reference=json.load(open(refpath))
comparisons=0
not_in_reference=[]
for shape,v in R.items():
    ref=reference.get(','.join(map(str,shape)))
    if ref is None:
        not_in_reference.append(shape)
        continue
    assert ref['mu']==v['mu'] and ref['poset_size']==v['poset_size']
    for p,b in ref['betti'].items():
        actual=[]
        for k in range(-1,sum(shape)-2):
            h=v['homology'].get(str(k),{})
            prev=v['homology'].get(str(k-1),{})
            actual.append(h.get('rank',0)+sum(t%int(p)==0 for t in h.get('torsion',[]))+sum(t%int(p)==0 for t in prev.get('torsion',[])))
        assert actual==b,(shape,p,actual,b)
        comparisons+=1
direct=list(map(json.loads,open('direct_recheck185.jsonl')))
assert len(direct)==4
for v in direct:
    assert v['homology']==R[canon(v)]['homology']
pi=json.load(open('pi1_replay185.json'))
assert len(pi)==4 and all(v['all_generators_trivial'] for v in pi)
deletions=json.load(open('deletion185.json'))+json.load(open('new_colour_deletions185.json'))
assert len(deletions)==15
cycles=json.load(open('top_cycles_verified185.json'))
assert cycles[1]['shape']==[18,4] and cycles[1]['rank_lower_bound']==110 and cycles[1]['minor_determinant']==4356
sign=json.load(open('row4_sign_certificate185.json'))
assert sign['first_values']['18']==-72
files=['homology185.py','validate185.py','replay_pi1_185.py','deletion185.py','row4_sign185.py',
       'verify_row4_sign185.py','summarize185.py','all_n10_verified185.json','row4_185.jsonl',
       'row4_large185.jsonl','direct_recheck185.jsonl','validation185.json','pi1_replay185.json',
       'pi1_summary185.json','deletion185.json','new_colour_deletions185.json','row4_sign_certificate185.json']
files += ['top_cycles185.py','verify_top_cycles185.py','top_cycles_4_4_185.json','top_cycles_18_4_185.json',
          'top_cycles_verified185.json','alternate_order185.json']
files += ['pi1_'+ '_'.join(map(str,s))+'.json' for s in [(2,2,2),(3,2,2),(3,3,2),(3,3,3)]]
summary=dict(n_le_10_shapes=len(base),n_le_10_at_least_two_colours=sum(len(v['shape'])>=2 for v in base),
             full_homologies=len(R),prime_comparisons=comparisons,reference_disagreements=0,
             computed_shapes_absent_from_reference=not_in_reference,coatom_deletions=len(deletions),
             additional_rational_obstruction_18_4=dict(top_betti_lower_bound=110,mu=-72,minor_determinant_mod_1000003=4356),
             fundamental_group_certificates=len(pi),independent_order_tests=sum(v['packing_order_tests'] for v in pi),
             direct_boundary_comparisons=len(direct),direct_augmented_faces=sum(sum(v['direct']['augmented_f_vector']) for v in direct),
             max_full_run_seconds=max(v['seconds'] for v in R.values()),max_direct_run_seconds=max(v['seconds'] for v in direct),
             max_recorded_rss_bytes=max(v['rss'] for v in list(R.values())+direct),
             hashes={p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in files},
             reference_sha256=hashlib.sha256(refpath.read_bytes()).hexdigest())
json.dump(summary,open('summary185.json','w'),indent=2)
print(json.dumps({k:v for k,v in summary.items() if k not in ['hashes']},indent=2))
