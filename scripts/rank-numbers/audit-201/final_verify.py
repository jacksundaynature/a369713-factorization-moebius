import json,math,collections
from functools import lru_cache
R={():[1]}
for line in open('ranks30.jsonl'):
 d=json.loads(line);R[tuple(d['shape'])]=d['W']
# Check unsigned-128 arithmetic bound using independent Stirling recurrence.
x=[1]
for n in range(1,31):x=[0]+[(x[k-1] if k-1<len(x) else 0)+k*(x[k] if k<len(x) else 0) for k in range(1,n+1)]
assert 30*sum(x)<2**128
# Audit row count using an independent integer-partition count recurrence.
p=[1]+[0]*30
for a in range(1,31):
 for n in range(a,31):p[n]+=p[n-a]
assert len(R)-1==sum(p[1:])==28628
failed=[]
for sh,w in R.items():
 if not sh:continue
 n=sum(sh);bad=[k for k in range(2,n) if w[k]**2<w[k-1]*w[k+1]]
 if bad:failed.append((sh,bad))
 down=False
 for a,b in zip(w[1:],w[2:]):
  if b<a:down=True
  assert not (b>a and down)
 assert bool(bad)==((len(sh)==1 and sh[0]>=4) or(len(sh)==2 and sh[0]>=4))
 assert w[1]==w[-1]==1
# Independently validate chain links by assigning fine blocks to coarse capacities.
ns={}
exec(open('posets.py').read().split('rows=[]')[0],ns)
make=ns['make']
@lru_cache(None)
def refines(p,q):
 if not p:return not q
 v=p[-1]
 for i,c in enumerate(q):
  if i and c==q[i-1]:continue
  if all(a<=b for a,b in zip(v,c)):
   r=tuple(b-a for a,b in zip(v,c));tail=q[:i]+q[i+1:]+((r,) if any(r) else ())
   if refines(p[:-1],tuple(sorted(tail))):return True
 return False
poset_count=links=0
for line in open('posets8.jsonl'):
 d=json.loads(line);nodes,_,_=make(d['shape']);N=len(nodes);M=d['matching']
 assert len({a for a,b in M})==len(M)==len({b for a,b in M})
 for a,b in M:assert len(nodes[a])>len(nodes[b]) and refines(nodes[a],nodes[b]);links+=1
 assert N-len(M)==d['width']==max(d['W'])
 anti=[nodes[i] for i in d['antichain']]
 assert len(anti)==d['width']
 for i,a in enumerate(anti):
  for b in anti[i+1:]:
   if len(a)!=len(b):assert not refines(a,b) and not refines(b,a)
 poset_count+=1;refines.cache_clear()
summary={'all_shapes':len(R)-1,'LC_failed_shapes':len(failed),'LC_failed_positions':sum(len(b) for a,b in failed),'one_colour_failed_shapes':sum(len(a)==1 for a,b in failed),'two_colour_failed_shapes':sum(len(a)==2 for a,b in failed),'posets_verified':poset_count,'chain_links_directly_verified':links,'30_Bell30':30*sum(x),'2^128':2**128}
json.dump(summary,open('final_verification.json','w'),indent=2)
print(json.dumps(summary,indent=2))
