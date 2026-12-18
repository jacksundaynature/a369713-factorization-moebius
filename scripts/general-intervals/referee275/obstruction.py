"""A numerical certificate and a direct constraint search, not colour refinement."""
import json,time,resource
from collections import Counter
from verify import le
D=json.load(open('verified.json'))
def unpack(name):
 d=D[name];return [tuple(g) for g in d['M']],[tuple(tuple(g) for g in r) for r in d['rs']]
def structure(name):
 M,R=unpack(name); idx={g:i for i,g in enumerate(M)}
 below=[{j for j,h in enumerate(M) if le(h,g)} for g in M]
 freq=[sum(g in r for r in R) for g in M]
 E=[i for i,g in enumerate(M) if len(g)==8 and freq[i]==len(R)]
 T=[i for i,g in enumerate(M) if len(g)==4 and freq[i]==len(R) and sum(len(M[j])==2 for j in below[i])==2]
 assert len(E)==len(T)==1
 e,t=E[0],T[0]
 A=[i for i in below[t] if len(M[i])==2 and sum(len(M[j])==3 and i in below[j] for j in below[t])==1]
 assert len(A)==1
 a=A[0]
 H=[h for h in range(len(M)) if len(M[h])==3 and a in below[h] and any(len(M[p])==2 for p in below[h]&below[e])]
 print(name,'E',M[e],'T',M[t],'mixed_atom',M[a],'invariant',len(H),'witnesses',[M[h] for h in H])
 return M,R,below,freq,(e,t,a)

def direct(A,B):
 M,R,lo,freq,special=A; N,S,lp,frq,sp=B; n=len(M)
 def sig(G,low,f,i): return (len(G[i]),f[i],tuple(sorted(Counter(len(G[j]) for j in low[i]).items())))
 # Domains preserve size, class incidence, and the ranks in the principal ideal.
 domains=[{j for j in range(n) if sig(M,lo,freq,i)==sig(N,lp,frq,j)} for i in range(n)]
 # Co-occurrence with multiplicity is also necessary for condition (b).
 co=[[sum(r.count(g)*r.count(h) for r in R) for h in M] for g in M]
 cp=[[sum(r.count(g)*r.count(h) for r in S) for h in N] for g in N]
 nodes=0;tried=0;failures=[]
 def rec(dom,mapping):
  nonlocal nodes,tried
  nodes+=1
  if len(mapping)==n: return mapping
  rest=[i for i in range(n) if i not in mapping]
  i=min(rest,key=lambda i:(len(dom[i]),0 if i in special else 1,i))
  if not dom[i]: failures.append(M[i]);return None
  for j in sorted(dom[i]):
   tried+=1; dd=[s.copy() for s in dom]; mm=dict(mapping);mm[i]=j; bad=False
   for k in rest:
    if k==i: continue
    dd[k]={l for l in dd[k] if l!=j and ((i in lo[k])==(j in lp[l])) and ((k in lo[i])==(l in lp[j])) and co[i][k]==cp[j][l]}
    if not dd[k]: failures.append(M[k]);bad=True;break
   if not bad:
    ans=rec(dd,mm)
    if ans is not None: return ans
  return None
 ans=rec(domains,{})
 print('direct_search','bijection_found',ans is not None,'nodes',nodes,'assignments_tried',tried,'first_empty_domain',failures[0] if failures else None)

 return ans

if __name__=='__main__':
 start=time.monotonic(); A=structure('F1'); B=structure('F2');direct(A,B)
 print('elapsed_seconds',round(time.monotonic()-start,3));print('peak_rss_bytes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
