import json, hashlib
from pathlib import Path
from doubling import rep
rows=[json.loads(s) for s in open('small.jsonl')]+[json.load(open('four_two.json')),json.load(open('triple.json'))]
assert len(rows)==15
for r in rows:
 mu=tuple(r['mu']); d=sum(mu)-1; assert rep(mu)==r['rep']
 for name in ['Y','Z']:
  H={int(k):v for k,v in r[name]['H'].items()};chi=sum((-1)**k*v[0] for k,v in H.items());assert chi==r[name]['chi']
  assert H.get(d,[0,[]])[1]==[]
 if 'Y' in r:assert r['Y']['H'][str(d)][0]==r['rep']['plus']
 assert r['Z']['chi']==r['mobius']
ranks=[json.loads(l) for l in open('comparison_rank.jsonl')];assert len(ranks)==11
for r in ranks:assert r['rank_mod_prime']==r['rational_upper_bound']==rep(tuple(r['mu']))['plus']
det=[json.loads(s) for s in open('detachment.jsonl')];ref=[json.loads(s) for s in open('refined_detachment.jsonl')];assert len(det)==len(ref)==10
v=json.load(open('validation.json'));assert v['krstic_prime_comparisons']==90
cy=json.load(open('cycle_checks.json'));assert cy['cycles']==182
names='doubling.py run_small.py small.jsonl four_two.json triple.json extras.py extras.json detachment.py detachment.jsonl refine_detachment.py refined_detachment.jsonl comparison_rank.py comparison_rank.jsonl validate.py validation.json check_cycles.py cycle_checks.json verify_results.py'.split()
files=[Path(n) for n in names]
report={'integral_three_object_cases':15,'direct_source_cycle_cases':8,'cycle_checks':182,'raw_orbit_or_poset_cases':22,'independent_order_pairs':116666,'prime_comparisons_with_supplied_data':90,'certified_rational_map_ranks':11,'detachment_cases':10,'files':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
Path('verification_summary.json').write_text(json.dumps(report,indent=2));print(json.dumps(report,indent=2))
