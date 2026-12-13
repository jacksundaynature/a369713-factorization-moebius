"""Check the transferred connecting map is a chain map on every raw relative cell."""
import json,time
from bcomp_exact import data,chains,Complex,axpy
records=[json.loads(l) for l in open('bcomp_verified_results.jsonl')]
results=[]
for d in records:
 if 'shape' not in d:continue
 s=d['shape'];W=d['W']
 if W is not None:W=[tuple(v) for v in W]
 P,up,ai,cij,ti,alpha=data(s,W);top=len(P)-1
 Bchs=chains(up,set(range(1,top))-set(ai));B=Complex(Bchs).run()
 assert not any(B.residual.values())
 count=0
 for k,cs in Bchs.items():
  if k<0:continue
  for c in cs:
   assert not B.project(k-1,B.raw(k,c))
   count+=1
 # On the relative summand, the connecting chain map is f([ai,c])=p_B([c]).
 # Hence f d_R([ai,c]) = -p_B d_B([c]) = 0, verified for every c above.
 # The following explicitly evaluates this sum with actual oriented faces.
 rc=0
 for a in ai:
  L=chains(up,up[a]-{top})
  for k,cs in L.items():
   if k<0:continue
   for c in cs:
    v={}
    for j in range(len(c)):
     f=c[:j]+c[j+1:]
     axpy(v,B.project(k-1,{B.ids[k-1][f]:(-1)**(j+1)}),1)
    assert not v
    rc+=1
 results.append({'shape':s,'projected_B_boundaries_zero':count,'connecting_chain_equations':rc})
 print(json.dumps(results[-1]),flush=True)
json.dump(results,open('bcomp_projection_validation.json','w'),indent=2)
