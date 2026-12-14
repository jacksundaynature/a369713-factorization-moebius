from engine import Poset,bits
import gzip,json
results=[]
for spec in json.load(open('connectivity_summary.json')):
 P=Poset(tuple(spec['shape'])); cores={}; seen=set()
 with gzip.open(spec['file'],'rt') as f:
  for line in f:
   d=json.loads(line)
   if d['type']=='poset':
    assert d['elements']==[[list(b) for b in p] for p in P.p]
   elif d['type']=='core':
    vs=set(d['vertices']); mask=sum(1<<x for x in vs)
    edges={(x,y) for x in vs for y in bits(P.up[x]&mask&~(1<<x))}
    adjacency={v:set() for v in vs}; killed=set()
    for a,b in d['tree']:
     assert (a,b) in edges and (a,b) not in killed
     killed.add((a,b)); adjacency[a].add(b); adjacency[b].add(a)
    reached=set(); stack=[min(vs)]
    while stack:
     x=stack.pop()
     if x not in reached: reached.add(x); stack.extend(adjacency[x]-reached)
    assert reached==vs and len(killed)==len(vs)-1
    for a,b,c in d['triangles']:
     es={(a,b),(a,c),(b,c)}
     assert es<=edges
     new=es-killed; assert len(new)==1
     killed|=new
    assert killed==edges
    cores[d['id']]=mask
   else:
    i,j=d['i'],d['j']; assert (i,j) not in seen; seen.add((i,j))
    mask=P.middle(i,j)
    for x,y in d['deletions']:
     assert x!=y and (mask>>x)&1 and (mask>>y)&1
     assert not(((P.up[x]|P.down[x])&mask)&~(P.up[y]|P.down[y]))
     mask&=~(1<<x)
    assert mask==cores[d['core']]
 expected={(i,j) for j in range(len(P.p)) for i in bits(P.down[j]&~(1<<j)) if P.rank(i,j)>=4}
 assert seen==expected
 results.append({'shape':spec['shape'],'certified_intervals':len(seen),'certified_cores':len(cores)})
 print('REPLAY PASS',results[-1],flush=True)
with open('connectivity_replay.json','w') as f:json.dump(results,f,indent=2)
