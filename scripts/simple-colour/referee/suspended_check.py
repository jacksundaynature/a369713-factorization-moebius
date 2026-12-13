"""Boundary matrices for the non-top interval (0, a^4 b^4 | xy)."""
import json
from check import Poset, canon, merges, homology, ROOT

W=canon([(1,0,0,0)]*4+[(0,1,0,0)]*4+[(0,0,1,0),(0,0,0,1)])
top=canon([(4,4,0,0),(0,0,1,1)])

def eligible(p):
    # Exactly the coarsenings below top: no block mixes its two supports.
    return all(not (b[0]+b[1] and b[2]+b[3]) for b in p)

P=Poset.__new__(Poset)
P.W=W
seen={W};todo=[W];edges={}
while todo:
    p=todo.pop(); edges[p]={q for q in merges(p) if eligible(q)}
    for q in edges[p]-seen:
        seen.add(q);todo.append(q)
P.p=sorted(seen,key=lambda p:(-len(p),p));P.index={p:i for i,p in enumerate(P.p)}
P.covers=[[P.index[q] for q in edges[p]] for p in P.p]
P.up=[set() for _ in P.p]
for i in reversed(range(len(P.p))):
    for j in P.covers[i]:
        P.up[i].add(j);P.up[i].update(P.up[j])
assert P.p[-1]==top and len(P.p)==218
H,f,smith=homology(P.faces())
assert H=={'5':{'free':0,'torsion':[2]},'6':{'free':8,'torsion':[]}}
result={'u':W,'v':top,'elements':len(P.p),'f':f,'H':H,'smith':smith}
(ROOT/'suspended44.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result))
