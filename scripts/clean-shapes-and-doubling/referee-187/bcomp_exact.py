"""Independent augmented order-complex boundaries and filtered unit cancellations.
No poset simplification, modular calculation, or inferred connecting maps.
"""
import json,time,sys,resource
from collections import defaultdict
from bcomp_count import poset,shape
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

def axpy(x,y,c):
 for j,v in y.items():
  w=x.get(j,0)+c*v
  if w:x[j]=w
  elif j in x:del x[j]

def reduce_col(v,piv):
 # Every pivot column has no earlier pivot row, so deterministic repeated reduction terminates.
 while True:
  rs=v.keys() & piv.keys()
  if not rs:return v
  r=min(rs); col=piv[r]; axpy(v,col,-v[r]//col[r])

def chains(up,vertices):
 vertices=set(vertices); result={-1:[()]}; layer=[(i,) for i in sorted(vertices)]
 k=0
 while layer:
  result[k]=layer
  layer=[c+(j,) for c in layer for j in sorted(up[c[-1]] & vertices)]
  k+=1
 return result

def smith(vectors,rows):
 rows=sorted(rows); ix={r:i for i,r in enumerate(rows)}
 if not rows or not vectors:return [],0
 M=Matrix(len(rows),len(vectors),lambda i,j:vectors[j].get(rows[i],0))
 S=smith_normal_form(M,domain=ZZ)
 ds=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
 return ds,len(ds)

class Complex:
 def __init__(self,chs):
  self.chs=chs; self.ids={k:{c:i for i,c in enumerate(cs)} for k,cs in chs.items()}
  self.piv={};self.killed={};self.residual={};self.survive={}
 def raw(self,k,c):
  if k==-1:return {}
  ix=self.ids[k-1]
  return {ix[c[:j]+c[j+1:]]:(-1)**j for j in range(k+1)}
 def run(self):
  for k,cs in self.chs.items():
   piv={};killed=set();res={};zero=set()
   for j,c in enumerate(cs):
    v={r:a for r,a in self.raw(k,c).items() if r not in self.killed.get(k-1,set())}
    reduce_col(v,piv)
    units=[r for r,a in v.items() if abs(a)==1]
    if units:
     r=min(units);piv[r]=v;killed.add(j)
    elif v:res[j]=v
    else:zero.add(j)
   changed=True
   while changed and res:
    changed=False
    for j,v in list(res.items()):
     reduce_col(v,piv)
     units=[r for r,a in v.items() if abs(a)==1]
     if units:
      r=min(units);piv[r]=v;killed.add(j);del res[j];changed=True
     elif not v:zero.add(j);del res[j]
   self.piv[k]=piv;self.killed[k]=killed;self.residual[k]=res;self.survive[k]=zero|set(res)
  self.groups={}
  for k in self.chs:
   rows=self.survive[k]-set(self.piv.get(k+1,{}))
   outgoing=self.residual[k]
   incoming=self.residual.get(k+1,{})
   if outgoing and incoming:raise RuntimeError('Adjacent nonunit differentials need joint Smith reduction')
   ds,rk=smith(list(incoming.values()),rows)
   outds,outrk=smith(list(outgoing.values()),self.survive.get(k-1,set())-set(self.piv[k]))
   free=len(rows)-rk-outrk;tors=[d for d in ds if d>1]
   if free or tors:self.groups[k]={'free':free,'torsion':tors}
  return self
 def project(self,k,v):
  v={r:a for r,a in v.items() if r not in self.killed.get(k,set())}
  return reduce_col(v,self.piv.get(k+1,{}))

def data(s,W=None):
 W=shape(s) if W is None else tuple(W)
 P,up=poset(W); bottom=P[0];r=len(bottom[0])-1
 x=tuple(int(j==r) for j in range(r+1))
 us=sorted(set(v for v in bottom if not v[-1]))
 assert bottom.count(x)==2 and all(v[-1]==0 or v==x for v in bottom)
 def merge_blocks(p,groups):
  p=list(p)
  for group in groups:
   for v in group:p.remove(v)
   p.append(tuple(map(sum,zip(*group))))
  return tuple(sorted(p))
 ai=[];cij=[];ti=[]
 for i,u in enumerate(us):
  ai.append(P.index(merge_blocks(bottom,[[u,x]])))
  ti.append(P.index(merge_blocks(bottom,[[u,x,x]])))
  for j in range(i,len(us)):
   v=us[j]
   if i==j and bottom.count(u)<2:continue
   cij.append(P.index(merge_blocks(bottom,[[u,x],[v,x]])))
 alpha=P.index(merge_blocks(bottom,[[x,x]]))
 return P,up,ai,cij,ti,alpha

def verify_d2(chs):
 C=Complex(chs);checked=0
 for k,cs in chs.items():
  if k<1:continue
  for c in cs:
   acc={}
   for i,a in C.raw(k,c).items():axpy(acc,C.raw(k-1,chs[k-1][i]),a)
   assert not acc
   checked+=1
 return checked

def run_case(s,W=None):
 t=time.time();P,up,ai,cij,ti,alpha=data(s,W);allv=set(range(1,len(P)-1)); Bv=allv-set(ai)
 chs=chains(up,allv);d2checks=verify_d2(chs);Bchs={k:[c for c in cs if not(set(c)&set(ai))] for k,cs in chs.items()}
 B=Complex(Bchs).run()
 if any(B.residual.values()):raise RuntimeError('B has nonunit boundary, not handled by map projection')
 D0=Complex(chains(up,allv-set(ai+cij+ti+[alpha]))).run()
 D1=Complex(chains(up,allv-set(ai+[alpha]))).run()
 assert not D0.groups
 m=len(P[0])-2
 from math import factorial
 from collections import Counter
 M=factorial(m)
 for u,n in Counter(v for v in P[0] if not v[-1]).items():M//=factorial(n)
 expected={k:dict(v) for k,v in B.groups.items()}
 if m-2 in expected:expected[m-2]['free']+=M
 else:expected[m-2]={'free':M,'torsion':[]}
 assert D1.groups==expected,(D1.groups,expected)
 # Independently check double detachment on every comparable pair.
 ix={p:i for i,p in enumerate(P)};r=len(P[0][0])-1;x=tuple(int(j==r) for j in range(r+1))
 detach=[]
 for p in P:
  q=tuple(sorted([v[:-1]+(0,) for v in p if any(v[:-1])]+[x,x]))
  detach.append(ix[q])
 for i,js in enumerate(up):
  assert detach[detach[i]]==detach[i]
  assert detach[i]==i or i in up[detach[i]]
  for j in js:assert detach[i]==detach[j] or detach[j] in up[detach[i]]
 assert {i for i in allv if detach[i]==0}==set(ai+cij+ti+[alpha])
 # Plain integral homology of Z, independently of the filtered reduction.
 Z=Complex(chs).run()
 # Links separately, with full boundary matrices.
 la=[Complex(chains(up,up[a]-{len(P)-1})).run().groups for a in ai]
 lc=[Complex(chains(up,up[c]-{len(P)-1})).run().groups for c in cij]
 # Filtered relative cancellation. Global row IDs distinguish B (negative IDs) from relative.
 relchs={k:[c for c in cs if set(c)&set(ai)] for k,cs in chs.items()}
 relids={k:{c:i for i,c in enumerate(cs)} for k,cs in relchs.items()}
 relkill={};relpiv={};maps=defaultdict(list);relranks={}
 for k,cs in relchs.items():
  piv={};killed=set();remaining={}
  for j,c in enumerate(cs):
   bv={};v={}
   for h in range(k+1):
    f=c[:h]+c[h+1:];coef=(-1)**h
    if f in relids.get(k-1,{}):
     rr=relids[k-1][f]
     if rr not in relkill.get(k-1,set()):v[rr]=coef
    else:bv[B.ids[k-1][f]]=coef
   bv=B.project(k-1,bv)
   v.update({-rr-1:coef for rr,coef in bv.items()})
   reduce_col(v,piv)
   units=[rr for rr,coef in v.items() if rr>=0 and abs(coef)==1]
   if units:
    rr=min(units);piv[rr]=v;killed.add(j)
   else:remaining[j]=v
  changed=True
  while changed:
   changed=False
   for j,v in list(remaining.items()):
    reduce_col(v,piv)
    units=[rr for rr,coef in v.items() if rr>=0 and abs(coef)==1]
    if units:
     rr=min(units);piv[rr]=v;killed.add(j);del remaining[j];changed=True
  if any(any(rr>=0 for rr in v) for v in remaining.values()):raise RuntimeError('relative nonunit differential')
  maps[k]=[remaining[j] for j in sorted(remaining)]
  relkill[k]=killed;relpiv[k]=piv;relranks[k]=len(remaining)
 # Some zero relative columns become lower pivots in the following degree.
 # Remove their map columns; their attaching vectors must be zero by d^2.
 mapgroups={};map_data={}
 for k,cs in relchs.items():
  # Recover actual surviving zero-column IDs in order.
  zids=[j for j in range(len(cs)) if j not in relkill[k]]
  vecs=[v for j,v in zip(zids,maps[k]) if j not in relpiv.get(k+1,{})]
  for j,v in zip(zids,maps[k]):
   if j in relpiv.get(k+1,{}) and v:raise RuntimeError('d^2 fails after relative cancellation')
  rows={-rr-1 for rr in B.survive.get(k-1,set())-set(B.piv.get(k,{}))}
  ds,rk=smith(vecs,rows)
  if vecs or rows:
   name='_'.join(map(str,s)) if W is None else str(s)
   rows_sorted=sorted(rows);rix={r:i for i,r in enumerate(rows_sorted)}
   with open('bcomp_map_'+name+'_'+str(k)+'.json','w') as f:json.dump({'shape':s,'W':W,'degree':k,'rows':len(rows),'cols':len(vecs),'columns':[{rix[r]:a for r,a in v.items()} for v in vecs]},f)
   map_data[k]={'domain':len(vecs),'target':len(rows),'rank':rk,'smith':ds,'kernel_free':len(vecs)-rk,'cokernel_free':len(rows)-rk,'cokernel_torsion':[d for d in ds if d>1]}
  # Actual differential left after both contraction phases reconstructs Z.
 for k in chs:
  out=map_data.get(k,{});inc=map_data.get(k+1,{})
  free=(out.get('domain',0)-out.get('rank',0))+(inc.get('target',0)-inc.get('rank',0))
  tors=inc.get('cokernel_torsion',[])
  if free or tors:mapgroups[k]={'free':free,'torsion':tors}
 assert mapgroups==Z.groups,(s,mapgroups,Z.groups)
 # Check all group sides of (24), including rank/torsion from separate link calculations.
 for k in chs:
  ag=[g.get(k-1,{'free':0,'torsion':[]}) for g in la]
  cg=[g.get(k-2,{'free':0,'torsion':[]}) for g in lc]
  assert all(not g['torsion'] for g in ag+cg)
  assert sum(g['free'] for g in ag)==map_data.get(k,{}).get('domain',0)
  assert sum(g['free'] for g in cg)==map_data.get(k,{}).get('target',0)
 return {'shape':s,'poset_size':len(P),'cells':{k:len(v) for k,v in chs.items()},'d2_checked_cells':d2checks,'W':W,'Z':Z.groups,'D0':D0.groups,'D1':D1.groups,'B':B.groups,'La':la,'Lc':lc,'connecting':map_data,'seconds':round(time.time()-t,3),'maxrss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
if __name__=='__main__':
 for s in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
  ans=run_case(s);print(json.dumps(ans),flush=True)
