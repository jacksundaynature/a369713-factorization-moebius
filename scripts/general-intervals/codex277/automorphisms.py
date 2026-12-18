from engine import Pair,isomorphism
from relations import decorated
from collections import Counter
import json
out=[]
for name,w,y in [('9.7',(1,1,3,3,5),(6,7)),('9.14',(1,2,3,4,4,6,6),(5,7,14))]:
 p=Pair(w,y);pos=p.poset();idx={z:i for i,z in enumerate(pos.nodes)}
 simple={idx[p.evaluate((g,))] for g in p.groups}
 maps=isomorphism(pos,pos,all_maps=True)
 good=[m for m in maps if {m[i] for i in simple}==simple]
 atom_indices=[i for i,r in enumerate(pos.ranks) if r==1]
 atoms_fixed=[m for m in maps if all(m[i]==i for i in atom_indices)]
 bad=next(m for m in maps if {m[i] for i in simple}!=simple)
 twins=[(i,j) for i in range(len(pos.nodes)) for j in range(i) if pos.down[i]==pos.down[j] and pos.ranks[i]>=2]
 r=dict(name=name,automorphisms=len(maps),simple_preserving=len(good),local_gluings=len(isomorphism(decorated(p),decorated(p),all_maps=True)),atom_pointwise_stabilizer=len(atoms_fixed),same_lower_cover_pairs=len(twins),bad_automorphism=[(pos.nodes[i],pos.nodes[bad[i]]) for i in range(len(bad))],rank2_table=[dict(node=pos.nodes[i],simple=i in simple,lower_covers=[pos.nodes[j] for j in sorted(pos.down[i])]) for i,rk in enumerate(pos.ranks) if rk==2])
 out.append(r);print(json.dumps(r),flush=True)
with open('automorphisms.json','w') as f:json.dump(out,f)
