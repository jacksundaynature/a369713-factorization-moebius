"""Independent reconciliation of exact computations and small witnesses."""
import json,csv
from pathlib import Path
import sympy as sp
R=Path(__file__).resolve().parent
rank={}
for line in open(R/'ranks_all30.jsonl'):
 r=json.loads(line);rank[tuple(r['shape'])]=list(map(int,r['ranks']))
counts={}
for name in ['posets_results.jsonl','posets_n10.jsonl']:
 count=0
 for line in open(R/name):
  r=json.loads(line);s=tuple(r['shape']);assert r['W_k']==rank[s],(name,s)
  count+=1
 counts[name]=count
count=0
for line in open(R/'parent_marked_rows.jsonl'):
 r=json.loads(line);s=(r['a'],)+(1,)*r['j']
 if s in rank:assert r['W']==rank[s],s;count+=1
counts['marked_vs_all30']=count
count=0
for line in open(R/'parent_twocolor_rows.jsonl'):
 r=json.loads(line);s=(r['a'],r['b'])
 if s in rank:assert r['W']==rank[s],s;count+=1
counts['two_colour_vs_all30']=count
# One-colour table uses the classical independent recurrence.
P=[[0]*(n+1) for n in range(31)];P[0][0]=1
for n in range(1,31):
 for k in range(1,n+1):P[n][k]=P[n-1][k-1]+(P[n-k][k] if k<=n-k else 0)
 assert P[n][1:]==rank[(n,)]
counts['ordinary_partition_rows']=30
# Directly factor explicit examples.
t=sp.Symbol('t')
for s in [(3,),(3,1),(2,1,1),(4,4)]:
 w=rank[s];f=sum(v*t**(k+1) for k,v in enumerate(w))
 print(s,w,'polynomial=',f,'factor=',sp.factor(f))
print(json.dumps(counts,indent=2))
(R/'parent_verification.json').write_text(json.dumps(counts,indent=2))
