"""Independent exact whole-complex check at (8,2), using integer unit pivots."""
from check_definitions import bottom,interval,packs,face_counts
from itertools import combinations
from pathlib import Path
import json

nodes=interval(bottom((8,2)),((8,2),))
proper=list(range(1,len(nodes)-1))
adj={i:{j for j in proper if i==j or packs(nodes[i],nodes[j]) or packs(nodes[j],nodes[i])} for i in proper}
remaining=set(proper); deletions=[]
while True:
    pair=next(((x,y) for x in sorted(remaining) for y in sorted(adj[x]&remaining-{x})
               if adj[x]&remaining <= adj[y]&remaining),None)
    if pair is None: break
    x,y=pair;deletions.append([x,y]);remaining.remove(x)
vs=sorted(remaining)
faces=[[(i,) for i in vs]]
while faces[-1]:
    nxt=[s+(j,) for s in faces[-1] for j in vs if j>s[-1]
         and all(j in adj[i] for i in s)]
    if not nxt: break
    faces.append(nxt)
print('reduced faces',list(map(len,faces)),flush=True)

def boundary_rank(cols,lower):
    index={s:i for i,s in enumerate(lower)}; pivots={};pending=[]
    def reduce(c):
        while True:
            row=next((i for i in c if i in pivots),None)
            if row is None: break
            a=c[row]
            for i,b in pivots[row].items():
                t=c.get(i,0)-a*b
                if t:c[i]=t
                elif i in c:del c[i]
        unit=next((i for i,a in c.items() if abs(a)==1),None)
        if unit is not None:
            a=c[unit];pivots[unit]={i:b*a for i,b in c.items()};return None
        return c or None
    for s in cols:
        c={index[s[:j]+s[j+1:]]:(-1)**j for j in range(len(s))}
        c=reduce(c)
        if c:pending.append(c)
    while pending:
        before=len(pivots);pending=[c for x in pending if (c:=reduce(x))]
        if len(pivots)==before:break
    assert not pending, 'Nonunit residual requires full Smith form; do not infer integral vanishing'
    return len(pivots)

ranks=[1]
for d in range(1,len(faces)):
    ranks.append(boundary_rank(faces[d],faces[d-1]));print('rank',d,ranks[-1],flush=True)
betti=[len(f)-ranks[d]-(ranks[d+1] if d+1<len(ranks) else 0) for d,f in enumerate(faces)]
edges=set(faces[1]);tree=[];seen={vs[0]}
while len(seen)<len(vs):
    e=next(e for e in sorted(edges) if (e[0] in seen)!=(e[1] in seen))
    tree.append(e);seen.update(e)
unknown=edges-set(tree);kills=[];triangles=faces[2]
while unknown:
    progress=False
    for t in triangles:
        es=set(combinations(t,2))&unknown
        if len(es)==1:
            e=es.pop();unknown.remove(e);kills.append([e,t]);progress=True
    assert progress, 'Simple-connectivity certificate incomplete'
mu=[]
for j,p in enumerate(nodes):mu.append(1 if not j else -sum(mu[i] for i in range(j) if packs(nodes[i],p)))
data={'shape':[8,2],'elements':len(nodes),'raw_f':face_counts(nodes[1:-1]),
      'deletions':deletions,'reduced_f':list(map(len,faces)),
      'boundary_ranks':ranks,'nonunit_smith_factors':[], 'reduced_betti':betti,
      'tree':tree,'triangle_eliminations':kills,'mobius':mu[-1]}
Path('certificates/global_8_2.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
assert betti==[0]*7+[9] and mu[-1]==-9
print('PASS global (8,2): integral top rank 9 and simply connected',flush=True)
