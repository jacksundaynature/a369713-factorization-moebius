"""Fresh checks of source certificate DATA, not its author's programs."""
import json,itertools
from functools import lru_cache
import sympy as s
from a4_nu import survivors
z=s.Symbol('z');y=s.Symbol('y')
@lru_cache(None)
def dyck(c,l=0,r=0,word=''):
 if l==r==c:return (word,)
 out=()
 if l<c:out+=dyck(c,l+1,r,word+'L')
 if r<l:out+=dyck(c,l,r+1,word+'R')
 return out
def mask(w,ch):
 pos=[i for i,t in enumerate(w) if t==ch]
 return sum(1<<i for i in range(len(pos)-1) if pos[i+1]==pos[i]+1)
Ds={};sizes=[]
for c in range(1,5):
 ws=dyck(c);sizes.append(len(ws))
 T=s.Matrix([[int(not(mask(a,'R')&mask(b,'L'))) for b in ws] for a in ws])
 Ds[c]=s.Poly((s.eye(len(ws))-z*T).det(method='domain-ge'),z).as_expr()
print('gap determinants',Ds,flush=True)
chambers=json.load(open('rows_b4_chambers.json'))
L=(1-y)**3*(1-y*y-y**4);D=1-y*y-y**4
C=s.Poly(1,y);emax=0;nt=0;sample_count=0
@lru_cache(None)
def forcing(p):
 ans=0
 for q,h in survivors(p):
  if len(q)==4:continue
  if len(q)==1:val=(1-y)**2*D
  elif len(q)==2:
   if q[0][1]!=q[1][1]:val=-(1-y)*D
   else:
    d=abs(q[0][0]-q[1][0])
    val=-(1-y)**2*(1-y*y+y**3) if not d else -(1-y)*(D+y**(d+3))
  else:
   one=[a for a,t in q if t==1]
   assert len(one)==2
   val=(1 if one[0]==one[1] else 2)*D
  ans-=(-1)**h*y**h*val
 return s.Poly(ans,y)
for chamber in chambers:
 named=chamber['named'];terms=chamber['terms'];nt+=len(terms)
 free=[i for i,(_,b) in enumerate(named) if b]
 for key,coeffs in terms.items():
  slope=list(map(int,key.split(',')))
  poly=s.Poly.from_list([int(v) for v in coeffs],y)
  base=sum((4-i)*v for i,(v,_) in enumerate(named))
  emax=max(emax,base+poly.degree())
  den=s.Poly(1,y)
  for i in free:den*=s.Poly(Ds[4-i].subs(z,y**(4-i+slope[i])),y)
  C=s.lcm(C,den)
 for values in itertools.product(range(3),repeat=len(free)):
  params=[0]*4
  for i,v in zip(free,values):params[i]=v
  gaps=[v+params[i] for i,(v,_) in enumerate(named)]
  coords=[];a=0
  for gap in gaps:a+=gap;coords.append(a)
  p=tuple((a,1) for a in coords)
  given=0
  for key,coeffs in terms.items():
   slope=list(map(int,key.split(',')))
   given+=s.Poly.from_list([int(v) for v in coeffs],y).as_expr()*y**sum(u*v for u,v in zip(slope,params))
  assert forcing(p)==s.Poly(given,y),(named,params)
  sample_count+=1
C*=s.Poly(L,y)
bound=C.degree()-s.degree(L,y)+emax
assert len(chambers)==256 and nt==304 and emax==40 and C.degree()==72 and bound==105
record={'chambers':len(chambers),'terms':nt,'sample_comparisons':sample_count,'baseline_plus_degree_max':emax,'common_denominator_degree':C.degree(),'cleared_numerator_degree_bound':int(bound),'gap_state_counts':sizes,'gap_determinants':{str(k):str(s.factor(v)) for k,v in Ds.items()},'common_denominator':str(s.factor(C.as_expr()))}
open('a4_certificate_audit.json','w').write(json.dumps(record,indent=2)+'\n')
print(record)
