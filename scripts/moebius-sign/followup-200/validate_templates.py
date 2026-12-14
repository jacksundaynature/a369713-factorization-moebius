"""Compare the template generating function with direct vector-partition enumeration."""
from split_correction import partitions
from itertools import permutations
import json,pathlib
counts={tuple(r['core']):r['coefficients'] for r in json.loads(pathlib.Path('template_counts.json').read_text())}
rows=[]
for core,m in [((3,),1),((3,),2),((3,),3),((4,),2)]:
 c=len(core);shape=core+(2,)*m;normal=[];orbits=set()
 for w in partitions(shape):
  if any(sum(b[c:])>1 for b in w):continue
  normal.append(w);forms=[]
  for per in permutations(range(m)):
   forms.append(tuple(sorted(b[:c]+tuple(b[c+j] for j in per) for b in w)))
  orbits.add(min(forms))
 expected=sum(counts[core][:m+1]);assert len(orbits)==expected
 rows.append(dict(core=core,m=m,labelled_sources=len(normal),source_orbits=len(orbits),expected=expected))
 print(rows[-1],flush=True);partitions.cache_clear()
pathlib.Path('template_validation.json').write_text(json.dumps(rows,indent=2))
