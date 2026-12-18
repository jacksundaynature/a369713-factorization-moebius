"""Search coarsenings of the given blocks; each trial is verified afresh."""
import time,json,resource
from itertools import combinations_with_replacement
from collections import Counter
from verify import *
start=time.monotonic(); trials=0; accepted=[]
SPECIAL={376,3551,8166,9432}

def iso_obstruction(rs,ss):
 # Joint refinement of inclusion and realization incidence, used only to screen.
 MM=[sorted(groups(rs)),sorted(groups(ss))];RR=[rs,ss]
 if len(MM[0])!=len(MM[1]): return True
 below=[];above=[];inc=[]
 for M,R in zip(MM,RR):
  below.append([[j for j,h in enumerate(M) if len(h)+1==len(g) and le(h,g)] for g in M])
  above.append([[j for j,h in enumerate(M) if len(h)==len(g)+1 and le(g,h)] for g in M])
  inc.append([[tuple(M.index(h) for h in r) for r in R if g in r] for g in M])
 col=[[len(g) for g in M] for M in MM]
 for _ in range(6):
  sig=[[ (col[s][i],tuple(sorted(col[s][j] for j in below[s][i])),tuple(sorted(col[s][j] for j in above[s][i])),tuple(sorted(tuple(sorted(col[s][j] for j in r)) for r in inc[s][i]))) for i in range(len(MM[s]))] for s in range(2)]
  palette={s:i for i,s in enumerate(sorted(set(sig[0]+sig[1])))}
  col=[[palette[s] for s in ss] for ss in sig]
  if Counter(col[0])!=Counter(col[1]): return True
 return False

def check(w,verbose=False):
 rs=realizations(w,y);M=groups(rs)
 if len(rs)<2 or {sum(g) for g in M}&set(w): return None
 for u,k,v in [(8166,3,3551),(9432,3,376)]:
  if not all(c12(w,y,rs,M,u,k,v)): return None
  if not c3(w,y,u,k,v)[0]: return None
 ends=[]
 for u,k,v in [(8166,3,3551),(9432,3,376)]:
  ww,yy=replace(w,y,u,k,v); rr=realizations(ww,yy); MM=groups(rr)
  if any(c3(ww,yy,*c)[0] for c in candidates(ww,yy,rr,MM)): return None
  if any(not common for _,_,common in splits(ww,yy,rr)): return None
  ends.append(rr)
 if not iso_obstruction(*ends): return None
 return rs,ends

def compatible_pair(a,b,rs):
 return all(any(le((a,b),g) for g in r) for r in rs)

current=W
# Deterministic best-first greedy reductions, keeping a fully verified counterexample.
while True:
 rr=realizations(current,y)
 wd,yd=replace(*replace(current,y,8166,3,3551),9432,3,376)
 extra=realizations(wd,yd)
 choices=[p for p in combinations_with_replacement(sorted(set(current)-SPECIAL),2) if le(p,current) and sum(p) not in SPECIAL and compatible_pair(*p,rr+extra)]
 changed=False
 for p in choices:
  trials+=1; ww=add(sub(current,p),(sum(p),))
  result=check(ww)
  if result:
   current=ww;accepted.append(p);changed=True
   print('ACCEPT','blocks',len(current),'merge',p,'W',current,flush=True)
   break
 if not changed: break
 if time.monotonic()-start>240: break
print('trials',trials,'accepted',accepted,'final_blocks',len(current),flush=True)
print('final_W',current,flush=True)
with open('smaller.json','w') as f: json.dump({'w':current,'y':y,'merges':accepted},f)
print('elapsed_seconds',round(time.monotonic()-start,3)); print('peak_rss_bytes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
