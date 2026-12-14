import json,itertools,math
from collections import Counter
R={():[1]}
for l in open('ranks30.jsonl'):
 r=json.loads(l);R[tuple(r['shape'])]=r['W']
ct=0
for sh,w in R.items():
 if sum(sh)>9:continue
 out=[0]*(sum(sh)+2)
 for alpha in itertools.product(*(range(a+1) for a in sh)):
  v=R[tuple(sorted(a for a in alpha if a))]
  for k,c in enumerate(v):out[k+1]+=c
 assert out==R[tuple(sorted(sh+(1,)))];ct+=1
ns={};exec(open('posets.py').read().split('rows=[]')[0],ns)
N=8
p=[[0]*(N+1) for _ in range(N+1)];p[0][0]=1
for a in range(1,N+1):
 for k in range(1,a+1):p[a][k]=p[a-1][k-1]+(p[a-k][k] if a>=k else 0)
core_ct=0
for beta in R:
 if not beta or sum(beta)>6:continue
 nodes,_,_=ns['make'](beta)
 out=[[0]*(a+sum(beta)+1) for a in range(N+1)]
 for core in nodes:
  f=[1]+[0]*N
  for mult in Counter(core).values():
   for step in range(1,mult+1):
    for a in range(step,N+1):f[a]+=f[a-step]
  ell=len(core)
  for a in range(N+1):
   for mass in range(a+1):
    for k,c in enumerate(p[a-mass]):
     if c:out[a][k+ell]+=f[mass]*c
 for a in range(N+1):
  sh=tuple(sorted(beta+((a,) if a else ())))
  assert out[a]==R[sh],(a,beta)
  core_ct+=1
print('singleton recurrence rows:',ct,'finite-core formula rows:',core_ct)
json.dump({'singleton_rows':ct,'finite_core_rows':core_ct},open('identity_checks_summary.json','w'))
