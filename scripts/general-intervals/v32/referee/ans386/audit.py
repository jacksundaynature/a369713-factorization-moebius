"""Reconcile all independent verification logs without using author code."""
from independent import ROOT
import json

def read(name):
    return json.loads((ROOT/name).read_text().splitlines()[0])

a,b=read('prepare_A.log'),read('prepare_B.log')
for d,size,ng in ((a,23,66),(b,24,62)):
    assert d['W_size']==size and d['rank']==16
    assert d['groups']==ng and d['families']==515623
    assert d['branch_sizes']==[187500,328125]
    assert len(d['realizations'])==2 and d['reduced'] and d['sum_free']
    assert len(d['common_families'])==2
for side in 'AB':
    d=read(f'equivalence_{side}.log')
    assert d['interval_elements']==515622
    assert len(d['equivalence_collisions'])==1
assert read('equivalence_A.log')['family_rank_counts']==read('equivalence_B.log')['family_rank_counts']
m=read('map_build.log')
assert m['map_size']==515623 and m['branch_maps_bijective'] and m['overlap_maps_agree']
assert m['equivalence_preserved']
rows=[read(f'covers_{i}.log') for i in range(5)]
end=edges=0
for d in rows:
    assert d['start']==end and d['families']==d['stop']-d['start']
    assert d['all_lower_cover_sets_match']
    end=d['stop']
    edges+=d['cover_incidences']
assert end==515623 and edges==4809374
print(json.dumps(dict(status='PASS',sides=2,realizations_per_side=2,
                      families_per_side=end,interval_elements_per_side=515622,
                      cover_incidences=edges,cover_chunks=rows),indent=2))
