import json,itertools,math,random
from fractions import Fraction
R={():[1]}
for l in open('ranks30.jsonl'):
 r=json.loads(l);R[tuple(r['shape'])]=r['W']
def at(v,k):return v[k] if 0<=k<len(v) else 0
N=12;random.seed(201)
inputs=[[int(i==r) for i in range(N)] for r in range(N)]
for ra in [Fraction(1,10000),Fraction(1,100),Fraction(1,2),Fraction(1),Fraction(2),Fraction(100)]:inputs.append([ra.numerator**i*ra.denominator**(N-1-i) for i in range(N)])
for _ in range(100):
 ratios=sorted([random.randint(1,100) for i in range(N-1)],reverse=True);x=[10**(N-1)]
 for ra in ratios:x.append(x[-1]*ra//10)
 inputs.append(x)
count=0;failure=[]
for sh in R:
 if not sh or sum(sh)>8:continue
 n=sum(sh);T=[[0]*N for _ in range(N+n+1)]
 for alpha in itertools.product(*(range(a+1) for a in sh)):
  w=R[tuple(sorted(a for a in alpha if a))]
  for r in range(1,N+1):
   fac=math.prod(math.comb(a-b+r-1,a-b) for a,b in zip(sh,alpha))
   for ell,c in enumerate(w):T[r+ell][r-1]+=fac*c
 for x in inputs:
  y=[sum(c*a for c,a in zip(row,x)) for row in T]
  bad=[k for k in range(2,len(y)-1) if y[k]*y[k]<y[k-1]*y[k+1]]
  if bad:failure.append({'core':sh,'input':x,'k':bad[0],'triple':y[bad[0]-1:bad[0]+2]});break
 count+=1
print('core transforms',count,'inputs',len(inputs),'failures',failure)
json.dump({'cores':count,'inputs':len(inputs),'failures':failure},open('core_transforms_summary.json','w'),indent=2)
