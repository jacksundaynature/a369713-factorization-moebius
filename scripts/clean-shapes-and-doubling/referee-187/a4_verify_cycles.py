"""Verify our new minor via explicit noncommutative polynomial expansion."""
import json
from collections import defaultdict
import sympy as s
cert=json.load(open('a4_cycles.json'))
def expand(c):
 if c[0]==c[1]:p={c[:2]:1}
 else:p={c[:2]:1,c[1]+c[0]:1}
 for m,ch in enumerate(c[2:],start=3):
  q=defaultdict(int)
  for w,v in p.items():q[w+ch]+=v;q[ch+w]+=(-1)**(m-2)*v
  p={w:v for w,v in q.items() if v}
 return p
columns=[expand(c) for c in cert['combs']]
a=[[col.get(w,0)%cert['prime'] for col in columns] for w in cert['words']]
p=cert['prime'];det=1
for i in range(len(a)):
 k=next(k for k in range(i,len(a)) if a[k][i])
 if k!=i:a[k],a[i]=a[i],a[k];det=-det
 det=det*a[i][i]%p
 inv=pow(a[i][i],-1,p)
 for k in range(i+1,len(a)):
  v=a[k][i]*inv%p
  a[k]=[(b-v*c)%p for b,c in zip(a[k],a[i])]
assert det==cert['det_mod']
assert s.isprime(p)
print({'status':'PASS','rank_lower':len(a),'det_mod':det,'method':'explicit associative-word expansion','prime_verified':p})
open('a4_verify_cycles.json','w').write(json.dumps({'status':'PASS','rank_lower':len(a),'det_mod':det,'method':'explicit associative-word expansion'},indent=2)+'\n')
