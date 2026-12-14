"""Check the completed referee artifacts and produce a concise audit manifest."""
import json, pathlib, collections, sys
sys.path.insert(0,'p1p2')
from refinement_checks import predicted, shapes_of_mass

def readrows(path):
    return [json.loads(s) for s in open(path) if s.strip()]

properties=[]
for name in ['all9','cheap10','extra10','few_colours','few_colours_extra']:
    rows=readrows('p1p2/'+name+'.jsonl')
    actual=[z for z in rows if 'shape' in z]
    assert len(actual)==rows[-1]['shapes']
    assert sum(z['elements'] for z in actual)==rows[-1]['elements']
    for z in actual:assert z['values']==predicted(tuple(z['shape']))
    properties+=actual
assert len(properties)==201
assert {tuple(z['shape']) for z in properties if sum(z['shape'])<=9}=={s for n in range(1,10) for s in shapes_of_mass(n)}
complements=[z for z in readrows('p1p2/complement_family.jsonl') if 'shape' in z]
assert len(complements)==20 and all(z['values']['complemented'] for z in complements)
local=readrows('rank3/local-scan.jsonl');extended=readrows('rank3/extended-scan.jsonl')
assert len(local)==138 and len(extended)==95
assert {tuple(z['shape']) for z in local}=={s for n in range(1,11) for s in shapes_of_mass(n)}
comparison=json.load(open('rank3/comparison.json'))
assert comparison['canonical_sets_equal'] and comparison['invariant_multisets_equal'] and comparison['direct_witnesses_verified']==1421
meta=json.load(open('rank3/independent-metadata.json'))
assert meta['types']==1421 and meta['profiles']=={'4':1270,'5':160,'6':4}
for which in ['local','extended']:
    assert json.load(open('rank3/'+which+'-membership.json'))['all_in_independent_catalogue']
poly=json.load(open('p4p5/audit.json'))
assert len(poly)==271
assert {tuple(z['shape']) for z in poly}=={s for n in range(1,13) for s in shapes_of_mass(n)}
assert sum(z['roots'] is not None for z in poly)==25
assert sum(z['rank_counts']==z['rank_counts'][::-1] for z in poly)==6
assert all((z['roots'] is not None)==(len(z['shape'])==1 or max(z['shape'])==1 or tuple(z['shape']) in [(2,1),(2,2)]) for z in poly)
manifest={
 'p1p2_direct_shapes':len(properties),
 'p1p2_direct_elements':sum(z['elements'] for z in properties),
 'complement_family_shapes':len(complements),
 'complement_family_elements':sum(z['elements'] for z in complements),
 'local_scan_shapes':len(local),'local_scan_elements':sum(z['elements'] for z in local),
 'local_rank2_intervals':sum(z['rank2'] for z in local),'local_rank3_intervals':sum(z['rank3'] for z in local),
 'extended_scan_shapes':len(extended),'extended_scan_elements':sum(z['elements'] for z in extended),
 'extended_rank2_intervals':sum(z['rank2'] for z in extended),'extended_rank3_intervals':sum(z['rank3'] for z in extended),
 'rank3_types':1421,'polynomial_shapes':len(poly),
 'polynomial_elements_represented':sum(sum(z['rank_counts']) for z in poly),
 'polynomial_orbits':sum(z['orbit_count'] for z in poly),
 'integral_split_shapes':25,'rank_symmetric_shapes':6,
 'all_assertions_passed':True}
json.dump(manifest,open('verification-manifest.json','w'),indent=2)
print(json.dumps(manifest,indent=2))
