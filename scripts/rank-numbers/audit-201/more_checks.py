import json,math,itertools
from fractions import Fraction
from collections import Counter
R={():[1]}
for l in open('ranks30.jsonl'):
 r=json.loads(l);R[tuple(r['shape'])]=r['W']
def at(v,k):return v[k] if 0<=k<len(v) else 0
S=[[1]]
for n in range(1,505):S.append([0]+[at(S[-1],k-1)+k*at(S[-1],k) for k in range(1,n+1)])
def t3(x):
 return [at(x,k-3)+(k-1)*at(x,k-2)+(k*(k+1)//2)*at(x,k-1)+k*(k+1)*(k+2)//6*at(x,k) for k in range(len(x)+3)]
def lc(w):return all(w[k]**2>=w[k-1]*w[k+1] for k in range(1,len(w)-1))
for j in range(1,501):
 w=t3(S[j]);assert lc(w)
 if j+3<=30:assert R[tuple(sorted([3]+[1]*j))]==w
# A finite geometric input probes ordinary LC preservation by T3.
x=[0]+[100**(6-i) for i in range(1,7)];y=t3(x)
print('T3 geometric-input probe',x,y,[(k,y[k-1],y[k],y[k+1]) for k in range(2,len(y)-1) if y[k]**2<y[k-1]*y[k+1]])
# Verify characteristic formulas from independently enumerated posets.
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
char_count=0;ref_count=0;mean_fail=[];refined_fail=[];adjfail=[]
for l in open('posets8.jsonl'):
 r=json.loads(l);sh=r['shape'];n=sum(sh);d=len(sh);w=r['W'];actual=r['whitney'][::-1]
 pred=None
 if d==1:pred=[1] if n==1 else [0]*(n-2)+[-1,1]
 elif max(sh)==1:
  pred=[1]
  for i in range(1,n):pred=mul(pred,[-i,1])
 elif d==2 and min(sh)==1:
  a=max(sh);pred=[(-1)**a]+[2*(-1)**(a-i) for i in range(1,a)]+[1]
 elif max(sh)==2 and sh.count(2)==1:
  j=d-1;pred=[j*(j+1)//2,-(j+1),1]
  for i in range(1,j):pred=mul(pred,[-i,1])
 if pred is not None:assert actual==pred,(sh,actual,pred);char_count+=1
 D={int(k):{int(e):v for e,v in dd.items()} for k,dd in r['distinct'].items()}
 ext=R[tuple(sorted(sh+[1]))]
 for k in range(1,n+2):
  assert ext[k]==at(w,k-1)+sum(e*v for e,v in D.get(k,{}).items());ref_count+=1
 # Each fixed-distinct-count slice need not be LC.
 for e in range(1,n+1):
  seq=[D.get(k,{}).get(e,0) for k in range(n+1)]
  for k in range(2,n):
   if seq[k]**2<seq[k-1]*seq[k+1] and len(refined_fail)<5:refined_fail.append([sh,e,k,seq])
print('characteristic formula rows:',char_count,'distinct refinement checks:',ref_count)
print('refinement LC failures',refined_fail)
# Ordinary ratio monotonicity restricted to incrementing an existing coordinate, with >=3 colours.
incfail=[]
for sh,w in R.items():
 if len(sh)<3:continue
 for i,a in enumerate(sh):
  if a<2:continue
  parent=list(sh);parent[i]-=1;parent=tuple(sorted(parent));v=R[parent]
  for k in range(2,len(v)):
   if w[k]*v[k-1]<w[k-1]*v[k] and len(incfail)<4:incfail.append([parent,sh,k,[v[k-1],v[k],w[k-1],w[k]]])
print('fixed-dimension >=3 ratio failure',incfail)
# Pointwise synchronization of all summands fails even with LC rows.
A=R[(1,)];B=R[(1,1,1)]
print('synchronization failure at k=2:',at(A,2)*at(B,2),at(A,1)*at(B,3))
json.dump({'T3_geometric_input_probe':x,'T3_output':y,'T3_hooks_checked':500,'characteristic_formula_rows':char_count,'distinct_refinement_checks':ref_count,'refinement_LC_failures':refined_fail,'fixed_dimension_ratio_failures':incfail},open('more_checks_summary.json','w'),indent=2)
