import json,time,resource
from collections import Counter
from verify import *
from inverse_tests import inverse_moves,terminals
from obstruction import direct

def smaller_structure(name):
 d=json.load(open('smaller_verified.json'))[name]
 M=[tuple(g) for g in d['M']]; R=[tuple(tuple(g) for g in r) for r in d['rs']]
 lo=[{j for j,h in enumerate(M) if le(h,g)} for g in M]
 freq=[sum(g in r for r in R) for g in M]
 def unique(pred):
  a=[i for i,g in enumerate(M) if pred(i,g)];assert len(a)==1;return a[0]
 e=unique(lambda i,g:len(g)==5 and freq[i]==len(R))
 b=unique(lambda i,g:len(g)==8 and freq[i]>0)
 t=unique(lambda i,g:len(g)==4 and freq[i]==len(R) and sum(len(M[j])==2 for j in lo[i])==2)
 a=unique(lambda i,g:i in lo[t] and len(g)==2 and sum(len(M[j])==3 and i in lo[j] for j in lo[t])==1)
 p=unique(lambda i,g:len(g)==2 and i in lo[e]&lo[b])
 hs=[]
 for h in lo[b]:
  if len(M[h])!=2:continue
  if any(len(M[q])==3 and a in lo[q] and h in lo[q] for q in range(len(M))) and any(len(M[q])==3 and p in lo[q] and h in lo[q] for q in lo[b]): hs.append(M[h])
 print('smaller',name,'E',M[e],'B',M[b],'T',M[t],'a',M[a],'p',M[p],'invariant',len(hs),'witnesses',hs)
 return M,R,lo,freq,(e,b,t,a,p)

start=time.monotonic();a=smaller_structure('F1');b=smaller_structure('F2');direct(a,b)
S=((3,)*5+(4,)*4,(6,8,8,9))
for name,(w,y) in [('S',S)]+[(f'T{i}',p) for i,p in enumerate(inverse_moves(*S))]:
 r=realizations(w,y); M=groups(r)
 print('inverse_example',name,'W',w,'y',y,'realizations',r,'M',sorted(M),'inverse_moves',len(inverse_moves(w,y)),'all_ranks',rank_counts(r,len(w)-len(y)))
# A literal k=5 application of Definition 5.1 is not an isomorphism.
w=(1,)*5;y=(5,);ww,yy=replace(w,y,1,5,None)
print('k5_C1_C2',c12(w,y,realizations(w,y),groups(realizations(w,y)),1,5,None),'C3',c3(w,y,1,5,None)[0])
print('k5_rank_counts',rank_counts(realizations(w,y),4),rank_counts(realizations(ww,yy),4))
print('elapsed_seconds',round(time.monotonic()-start,3));print('peak_rss_bytes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
