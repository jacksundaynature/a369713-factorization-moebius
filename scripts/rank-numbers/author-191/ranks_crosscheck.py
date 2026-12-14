import json,sys
from ranks_audit import direct
files=['ranks_all40.jsonl','ranks_twos100.jsonl','ranks_three50.jsonl']
selected={(8,6,4),(20,3,2),(50,1,1),(2,2,2,2,2)}
found={};checks=[];squarefree=0;onecolor=0
reference={}
for index,path in enumerate(files):
 for line in open(path):
  try:r=json.loads(line)
  except json.JSONDecodeError:break
  shape=tuple(r['shape']);w=list(map(int,r['ranks']));n=sum(shape)
  if index==0:reference[shape]=w
  elif shape in reference:
   assert reference[shape]==w,(path,shape)
   checks.append((path,shape))
  if shape in selected:
   if shape in found:assert found[shape]==w
   found[shape]=w
  if len(shape)==1:
   p=[[0]*(n+1) for _ in range(n+1)];p[0][0]=1
   for m in range(1,n+1):
    for k in range(1,m+1):p[m][k]=p[m-1][k-1]+(p[m-k][k] if m>=k else 0)
   assert p[n][1:]==w
   onecolor+=1
  if all(x==1 for x in shape):
   s=[1]
   for m in range(1,n+1):s=[0]+[(s[k-1] if k-1<len(s) else 0)+(k*s[k] if k<len(s) else 0) for k in range(1,m+1)]
   assert s[1:]==w
   squarefree+=1
for shape,w in found.items():assert direct(shape)==w
assert set(found)==selected
summary={'overlap_rows_compared':len(checks),'onecolor_rows_checked_against_partition_recurrence':onecolor,'squarefree_rows_checked_against_Stirling_recurrence':squarefree,'additional_direct_GF_shapes':[list(s) for s in sorted(found)]}
json.dump(summary,open('ranks_crosscheck_result.json','w'),indent=2)
print(json.dumps(summary,indent=2))
