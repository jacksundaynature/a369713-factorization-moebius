"""Recheck successful additional finite certificates using interval DP."""
import json
import numpy as np
P=1000003
checks=[]
def pairing(w,c):
 wp=[0];cp=[0]
 for a,b in zip(w,c):wp.append(wp[-1]+int(a));cp.append(cp[-1]+int(b))
 n=len(w);d=[int(wp[l+2]-wp[l]==cp[2]) for l in range(n-1)]
 for m in range(3,n+1):d=[((-1)**(m-2)*d[l+1]+d[l]) if wp[l+m]-wp[l]==cp[m] else 0 for l in range(n-m+1)]
 return d[0]
for q in json.load(open('a4_finite_cycles.json')):
 if not q['threshold_met']:continue
 a=np.array([[pairing(w,c)%P for c in q['combs']] for w in q['words']],dtype=np.int64);det=1
 for i in range(len(a)):
  k=next(k for k in range(i,len(a)) if a[k,i])
  if k!=i:a[[k,i]]=a[[i,k]];det=-det
  v=int(a[i,i]);det=det*v%P
  for k in range(i+1,len(a)):a[k]=(a[k]-int(a[k,i])*pow(v,-1,P)%P*a[i])%P
 assert det==q['diagonal_product_mod']
 checks.append({'a':q['a'],'rank_lower':len(a),'det_mod':det})
print(checks)
open('a4_verify_finite.json','w').write(json.dumps(checks,indent=2)+'\n')
