import json,math
from collections import Counter
R={():[1]}
for l in open('ranks30.jsonl'):
 r=json.loads(l);R[tuple(r['shape'])]=r['W']
def at(v,k):return v[k] if 0<=k<len(v) else 0
def lc(v):return all(v[k]*v[k]>=v[k-1]*v[k+1] for k in range(1,len(v)-1))
def unim(v):
 down=False
 for a,b in zip(v,v[1:]):
  if b<a:down=True
  if b>a and down:return False
 return True
# Independent ordinary partition recurrence, then rational-factor filters.
N=1000
P=[[0]*(N+1) for _ in range(N+1)];P[0][0]=1
for a in range(1,N+1):
 for k in range(1,a+1):P[a][k]=P[a-1][k-1]+(P[a-k][k] if a>=k else 0)
def filt(data,step):
 out=[v[:] for v in data]
 for a in range(step,N+1):
  for k in range(a+1):out[a][k]+=out[a-step][k]
 return out
F1=filt(P,1);F11=filt(F1,1);F12=filt(F1,2);F123=filt(F12,3)
checks=0
with open('two_colour1000.jsonl','w') as f:
 for b in range(1,4):
  for a in range(1,N+1):
   if b==1:w=[at(F1[a],k-1) for k in range(a+b+1)]
   elif b==2:w=[at(F1[a],k-1)+at(F12[a],k-2) for k in range(a+b+1)]
   else:w=[at(F1[a],k-1)+at(F11[a],k-2)+at(F123[a],k-3) for k in range(a+b+1)]
   assert lc(w) and unim(w),(a,b)
   if a+b<=30:assert R[tuple(sorted((a,b)))]==w
   f.write(json.dumps({'shape':[a,b],'W':w})+'\n');checks+=1
print('two-colour checks',checks,flush=True)
# Positive Burnside formula for the pair-colour family.
S=[[1]]
for n in range(1,81):S.append([0]+[at(S[-1],k-1)+k*at(S[-1],k) for k in range(1,n+1)])
def twos(m,j):
 n=2*m+j;out=[0]*(n+1)
 for r in range(m+1):
  for s in range(r+1):
   pref=math.comb(m,r)*math.comb(r,s)
   for ell in range(s+1):
    coeff=pref*(2**(s-ell))*S[s][ell]
    if not coeff:continue
    for b,v in enumerate(S[n-r-s]):out[b+2*ell]+=coeff*v
 assert all(v%(2**m)==0 for v in out)
 return [v//(2**m) for v in out]
ct=0;agree=0
with open('twos40.jsonl','w') as f:
 for m in range(41):
  for j in range(41-m):
   if m+j==0:continue
   w=twos(m,j);assert lc(w),(m,j)
   sh=(1,)*j+(2,)*m
   if sum(sh)<=30:assert R[sh]==w;agree+=1
   f.write(json.dumps({'m':m,'j':j,'W':w})+'\n');ct+=1
print('twos checks',ct,'overlap',agree,flush=True)
json.dump({'two_colour':checks,'twos':ct,'twos_overlap':agree},open('families_summary.json','w'))
