"""Retain replayable dominated-vertex and pi_1 certificates for every required interval."""
from engine import *
import gzip

def collapse_trace(P,mask):
 trace=[]
 while popcount(mask)>1:
  changed=False
  for x in bits(mask):
   neigh=(P.up[x]|P.down[x])&mask
   for y in bits(neigh&~(1<<x)):
    if not(neigh&~(P.up[y]|P.down[y])):
     trace.append((x,y)); mask&=~(1<<x); changed=True; break
   if changed: break
  if not changed: break
 return mask,trace

def pi_certificate(P,mask):
 vs=list(bits(mask)); edges=[(x,y) for x in vs for y in bits(mask&P.up[x]&~(1<<x))]
 tri=[(x,y,z) for x,y in edges for z in bits(mask&P.up[y]&~(1<<y))]
 parent={v:v for v in vs}
 def root(x):
  while parent[x]!=x: x=parent[x]
  return x
 tree=[]; killed=set()
 for e in edges:
  a,b=map(root,e)
  if a!=b: parent[a]=b; tree.append(e); killed.add(e)
 assert len({root(x) for x in vs})==1
 relations=[]; changed=True
 while changed:
  changed=False
  for a,b,c in tri:
   rem=[e for e in [(a,b),(a,c),(b,c)] if e not in killed]
   if len(rem)==1: killed.add(rem[0]); relations.append((a,b,c)); changed=True
 assert len(killed)==len(edges)
 return {'vertices':vs,'tree':tree,'triangles':relations}

summary=[]
for shape in [(14,),(7,3),(3,3,3)]:
 P=Poset(shape); seen={}; counts=Counter()
 filename='connectivity_'+ '_'.join(map(str,shape))+'.jsonl.gz'
 with gzip.open(filename,'wt') as f:
  f.write(json.dumps({'type':'poset','shape':shape,'elements':P.p})+'\n')
  for j in range(len(P.p)):
   for i in bits(P.down[j]&~(1<<j)):
    if P.rank(i,j)<4: continue
    mask,trace=collapse_trace(P,P.middle(i,j))
    if mask not in seen:
     cid=len(seen); seen[mask]=cid
     cert=pi_certificate(P,mask)
     f.write(json.dumps({'type':'core','id':cid,**cert})+'\n')
     counts['cores']+=1; counts['tree_edges']+=len(cert['tree']); counts['triangle_relations']+=len(cert['triangles'])
    f.write(json.dumps({'type':'interval','i':i,'j':j,'core':seen[mask],'deletions':trace})+'\n')
    counts['intervals']+=1
 summary.append({'shape':shape,'file':filename,**counts})
 print(summary[-1],flush=True)
with open('connectivity_summary.json','w') as f: json.dump(summary,f,indent=2)
