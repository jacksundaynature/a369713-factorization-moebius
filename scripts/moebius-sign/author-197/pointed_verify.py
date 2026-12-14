import math,json,time
from collections import Counter
from independent import partitions,refinements
shapes=[(2,2,1),(3,3,1),(4,2,1,1),(2,1,1,1)]
cache={}
def lower_mu(v):
 if v in cache:return cache[v]
 ps=sorted(refinements(v),key=lambda x:(-len(x),x));mu={ps[0]:1}
 for q in ps[1:]:mu[q]=-sum(mu[z] for z in refinements(q) if z!=q)
 cache.update(mu);return mu[v]
counts=[]
for s in shapes:
 p=sorted(partitions(s),key=lambda p:(-len(p),p));idx={v:i for i,v in enumerate(p)}
 down=[sorted(idx[q] for q in refinements(v) if q!=v) for v in p]
 bot=[0]*len(p);bot[0]=1;top=[0]*len(p);top[-1]=1
 up=[[] for _ in p]
 for j,di in enumerate(down):
  for i in di:up[i].append(j)
 for j in range(1,len(p)):bot[j]=-sum(bot[i] for i in down[j])
 for i in range(len(p)-2,-1,-1):top[i]=-sum(top[j] for j in up[i])
 for j,v in enumerate(p):
  B=next(b for b in v if b[-1]);q=tuple(b[:-1] for b in v if b is not B)
  # B is the unique marked tuple occurrence, so identity deletion is safe here.
  b=B[:-1];t=sum(b);coef=math.factorial(t)
  for x in b:coef//=math.factorial(x)
  assert bot[j]==(-1)**t*coef*lower_mu(tuple(sorted(q))), (s,v)
  rem=[b for b in v if not b[-1]];k=len(rem);num=math.factorial(k)
  for x in Counter(rem).values():num//=math.factorial(x)
  assert top[j]==(-1)**k*num,(s,v)
 counts.append(dict(shape=s,elements=len(p)))
print('PASS',counts)
json.dump(dict(status='PASS',records=counts),open('pointed_verification.json','w'),indent=2)
