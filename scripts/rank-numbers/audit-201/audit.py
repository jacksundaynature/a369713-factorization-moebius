import json, itertools, math
from collections import Counter
from functools import lru_cache
R={():[1]}
for line in open('ranks30.jsonl'):
 d=json.loads(line);R[tuple(d['shape'])]=d['W']

def val(sh,k):
 w=R[tuple(sorted(x for x in sh if x))]
 return w[k] if 0<=k<len(w) else 0
fail=[];unim=[];pen=0
for sh,w in R.items():
 if not sh:continue
 n=sum(sh);bad=[k for k in range(2,n) if w[k]**2<w[k-1]*w[k+1]]
 if bad:fail.append({'shape':sh,'positions':bad})
 if any(w[k]<w[k+1] for k in range(1,n) if any(w[h]>w[h+1] for h in range(1,k))):unim.append(sh)
 if n>=3:
  d=len(sh);r=sum(x>=2 for x in sh);s=sum(x>=3 for x in sh);u=sum(x>=4 for x in sh)
  assert w[n-1]**2-w[n-2]==d*(d+1)*(d+2)*(3*d-7)//24+d-r+d*(r-s)+r-u
  pen+=1
 expected=(len(sh)==1 and sh[0]>=4) or (len(sh)==2 and min(sh)>=4)
 assert bool(bad)==expected
 if len(sh)==2 and bad:assert bad==[n-1]
json.dump(fail,open('failures30.json','w'),indent=2)
# Independent product, each nonzero vector an unbounded type of block.
def euler(sh):
 d=len(sh);states=list(itertools.product(*(range(a+1) for a in sh)))
 dp={v:[0]*(sum(v)+1) for v in states};dp[(0,)*d][0]=1
 for v in states[1:]:
  for dest in states:
   if all(dest[i]>=v[i] for i in range(d)):
    src=tuple(dest[i]-v[i] for i in range(d))
    for k,a in enumerate(dp[src]):dp[dest][k+1]+=a
 return dp[sh]
euler_n=0
for sh,w in R.items():
 if sh and sum(sh)<=8:
  assert euler(sh)==w,(sh,euler(sh),w);euler_n+=1
# One-step ratio monotonicity; singleton-extension version separately.
ratio=[];ratio3=[];ratiosimple=[]
for sh,w in R.items():
 if not sh:continue
 parents=set()
 for i in range(len(sh)):
  p=list(sh);p[i]-=1;p=tuple(sorted(x for x in p if x));parents.add(p)
 for p in sorted(parents):
  v=R[p]
  for k in range(2,len(v)):
   if w[k]*v[k-1]<w[k-1]*v[k]:
    e={'parent':p,'child':sh,'k':k,'values':[v[k-1],v[k],w[k-1],w[k]]}
    if len(ratio)<5:ratio.append(e)
    if len(p)>=3 and len(ratio3)<5:ratio3.append(e)
    if len(sh)==len(p)+1 and len(ratiosimple)<5:ratiosimple.append(e)
summary={'shapes':len(R)-1,'failed_shapes':len(fail),'failed_positions':sum(len(d['positions']) for d in fail),'unimodality_failures':unim,'penultimate_checks':pen,'euler_agreements':euler_n,'ratio_counterexamples':ratio,'ratio_counterexamples_3colours':ratio3,'singleton_ratio_counterexamples':ratiosimple}
json.dump(summary,open('audit_summary.json','w'),indent=2)
print(json.dumps(summary,indent=2))
