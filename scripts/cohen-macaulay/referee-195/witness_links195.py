"""Finish the large witness using the proved double-detachment exact sequence."""
from audit195 import *
import re

start=time.monotonic();P=Poset((3,2,2,2));x=3
units=[tuple(int(i==j) for j in range(4)) for i in range(4)]
cases=[('atom',[(x,i)]) for i in range(3)]
cases += [('separated',[(x,i),(x,j)]) for i in range(3) for j in range(i,3)]
rows=[];A=C=0
for kind,merges in cases:
    W=list(P.p[0])
    for i,j in merges:
        W.remove(units[i]);W.remove(units[j]);W.append(tuple(a+b for a,b in zip(units[i],units[j])))
    u=P.idx[tuple(sorted(W))];dim=len(W)-3; mask=P.up[u]&P.down[-1]
    h=homology(P,mask);assert h['euler']==P.mobius(u,P.n-1)
    # Only the vanishing range is needed; these links need not be CM.
    assert all(int(d)>=dim-1 for d in h['groups'])
    rank=h['groups'].get(str(dim),{}).get('free',0)
    if kind=='atom':A+=rank
    else:C+=rank
    row={'kind':kind,'merges':merges,'lower':u,'dimension':dim,'link_size':bin(mask).count('1'), 'homology':h}
    rows.append(row);print(kind,merges,dim,rank,flush=True)

log=(ROOT/'morse3222_bounded.log').read_text()
assert 'critical {6: 347130,' in log
assert 'degree 6 rank 346290 torsion 0' in log
assert 'degree 5 rank 543645 torsion 0' in log
top=347130-346290; lower=889944-346290-543645
assert (top,lower)==(840,9)
mu=P.mobius(0,P.n-1);assert top-lower==mu==831
out={'shape':[3,2,2,2],'method':'double-detachment links plus completed exact top Morse boundary',
     'atom_link_rank_sum':A,'separated_link_rank_sum':C,'top_critical_cells':347130,'top_boundary_rank':346290,
     'degree5_critical_cells':889944,'degree5_boundary_rank':543645,
     'top_two_boundaries_nonunit_factors':[], 'homology':{'groups':{'5':{'free':lower,'torsion':[]},'6':{'free':top,'torsion':[]}},'euler':mu},
     'links':rows,'seconds':time.monotonic()-start,'rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
(ROOT/'witness3222_links.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='links'}),flush=True)
