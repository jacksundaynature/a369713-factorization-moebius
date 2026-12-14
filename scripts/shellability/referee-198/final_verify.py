"""Consolidate completed evidence without treating partial scans as results."""
import array
import hashlib
import json
import subprocess
import sys
from independent import ROOT,DATA

cert=json.loads((ROOT/'certificate_audit.json').read_text())
assert len(cert)==21
assert sum('positive_states' in r for r in cert)==18
assert sum('dead_prefixes' in r for r in cert)==3
assert sum(r.get('positive_states',0) for r in cert)==23385
expected_h=[1,677,21766,131602,214767,101594,12001,190]
for name in ['shell_1_1.bin','shell_2_1.bin','shell_dual_obstruction.bin']:
    d=json.loads((ROOT/(name+'.audit.json')).read_text())
    assert d['sha256']==hashlib.sha256((DATA/name).read_bytes()).hexdigest()
    if 'obstruction' not in name:
        assert d['facets']==482598 and d['restriction_counts']==expected_h
        assert d['faces_including_empty']==4994304
    else:
        assert d['facets']==25221
nodes=json.loads((DATA/'shell_nodes.json').read_text())
assert nodes['partitions'][674]==[[1,1,1],[2,2,2]]
raw=array.array('Q');raw.frombytes((DATA/'shell_1_1.bin').read_bytes())
if sys.byteorder!='little': raw.byteswap()
link=array.array('Q',(x&((1<<48)-1) for x in raw if x>>48==nodes['local'][674]))
if sys.byteorder!='little': link.byteswap()
assert link.tobytes()==(DATA/'shell_dual_obstruction.bin').read_bytes()

pointed=[json.loads((ROOT/('pointed_'+s+'.json')).read_text()) for s in ['2_2_1','3_2_1','3_3_1']]
assert sum(r['intervals'] for r in pointed)==2033
assert sum(r['fixed'] for r in pointed)==573
assert [r['whole_facets'] for r in pointed]==[61,353,2739]

forward=json.loads((ROOT/'3_3_3_rao_interval_scan.json').read_text())
assert forward['strict_intervals']==27218 and len(forward['bad'])==1
assert forward['bad'][0]['size']==686
dual14=json.loads((ROOT/'14_dual_interval_scan.json').read_text())
assert dual14['strict_intervals']==5173 and len(dual14['bad'])==15
assert dual14['min_bad_size']==88 and dual14['min_bad_rank']==7
dual333=json.loads((ROOT/'333_dual_minimum.json').read_text())
assert dual333['smallest_size']==192 and len(dual333['minimal_intervals'])==3
assert not dual333['lower_rank_bad'] and dual333['lower_rank_positive']==26839
assert dual333['positive_size_at_most_minimum']==27157
for suffix in ['11','12','13','14','7_3','3_3_2']:
    el=json.loads((ROOT/('el_'+suffix+'.json')).read_text())
    assert el['tests']==768 and len(el['failures'])==768 and el['max_witness_rank']==2
cross=json.loads((ROOT/'crosscheck.json').read_text())
assert sum(r['all_pair_comparisons'] for r in cross['orders'])==3763781
assert cross['permutation_crosscheck_states']==2120
assert sum(r['cm_shellable'] for r in cross['classification_counts'])==111
assert sum(r['cl'] for r in cross['classification_counts'])==109

sources=[DATA/r['file'] for r in cert]+[DATA/n for n in ['shell_nodes.json','shell_1_1.bin','shell_2_1.bin','shell_dual_obstruction.bin']]
hashes={str(p.relative_to(DATA)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
local={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.iterdir() if p.suffix in ['.py','.json','.gz'] and p.name not in ['final_verification.json','manifest.json']}
(ROOT/'manifest.json').write_text(json.dumps({'source_data':hashes,'local_artifacts':local},indent=2))
timestamp=subprocess.check_output(['env','TZ=Asia/Tokyo','date','+%Y-%m-%d %H:%M:%S JST'],text=True).strip()
result={'status':'PASS','timestamp':timestamp,'rao_certificates':21,'positive_certificates':18,'negative_certificates':3,
        'source_files_hashed':len(sources),'local_artifacts_hashed':len(local),
        'shellings':3,'pointed_intervals':2033,'classification_shapes_through_10':138,
        'not_used':['scan333_dual.log','scan333_dual_completed.log'],
        'limitations':['The five non-CM homology obstructions are inherited from ANS-190/ANS-193, not recomputed.',
                       'The two abandoned broad dual scans provide no exhaustive-completion claim. The completed ascending-size scan establishes minimality.']}
(ROOT/'final_verification.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
