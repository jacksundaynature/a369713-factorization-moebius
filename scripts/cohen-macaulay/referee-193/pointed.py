from engine import *
signal.alarm(1100)
def test(shape):
 P=Poset(shape); H={}; stats=Counter(); max_dimension=-1
 def get(i,j):
  mask=P.strong_core(P.middle(i,j))
  if mask not in H: H[mask]=homology(P.faces(mask))
  return H[mask]
 for j in range(len(P.p)):
  for i in bits(P.down[j]&~(1<<j)):
   stats['strict']+=1; r=P.rank(i,j); u,v=P.p[i],P.p[j]
   w=next(b for b in u if b[-1]); bv=next(b for b in v if b[-1])
   h=get(i,j)
   if w==bv: stats['fixed']+=1; continue
   stats['growing']+=1
   if r==1: stats['growing_rank1']+=1; continue
   stats['formula']+=1; mask=P.up[i]&P.down[j]; A=[]; D={}
   for z in bits(mask):
    p=list(P.p[z]); bz=next(b for b in p if b[-1]); p.remove(bz); p.append(w)
    residual=tuple(a-b for a,b in zip(bz,w))
    if any(residual): p.append(residual)
    d=P.idx[tuple(sorted(p))]; D[z]=d
    assert (P.up[i]>>d)&1 and (P.down[z]>>d)&1 and (P.down[j]>>d)&1
    if d==i and z!=i: A.append(z)
   for z,d in D.items():
    assert D[d]==d
    for zz in bits(P.up[z]&mask): assert (P.up[d]>>D[zz])&1
   rhs=Counter(); tors=defaultdict(list)
   for a in A:
    ha=get(a,j)
    for degree,b in ha['betti'].items(): rhs[str(int(degree)+1)]+=b
    for degree,t in ha['torsion'].items(): tors[str(int(degree)+1)]+=t
   assert dict(rhs)==h['betti'],(shape,u,v,rhs,h)
   assert {k:sorted(t) for k,t in tors.items()}==h['torsion']
   stats['atom_summands']+=len(A)
 stats['elements']=len(P.p); stats['cached_homologies']=len(H)
 print(shape,dict(stats),flush=True)
 return {'shape':shape,**stats}
res=[]
for shape in [(2,2,1),(3,2,1),(4,1),(3,3,1),(2,2,1,1)]:
 res.append(test(shape))
 with open('pointed.json','w') as f: json.dump(res,f,indent=2)
