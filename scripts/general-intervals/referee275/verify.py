"""Independent finite verifier. Only Python standard library; no author imports."""
from collections import Counter, defaultdict
from itertools import product, combinations
from functools import lru_cache
import json, resource, time

resource.setrlimit(resource.RLIMIT_CPU, (1100,1100))
W=tuple(sorted([376]*3+[636]*2+[1678]*2+[2127,2520]+[3344]*2+[3346]+[3551]*2+[5028,5034,7572]+[8166]*4+[9230]*3+[9432]*4+[12546,17562]))
y=(17598,24288,28049,28672,31026,43730)
G1=(3551,8166,8166,8166); G2=(376,9432,9432,9432)

def add(*xs): return tuple(sorted(v for x in xs for v in x))
def sub(a,b):
 c=Counter(a); c.subtract(b)
 assert min(c.values(),default=0)>=0
 return tuple(sorted(c.elements()))
def le(a,b): return not (Counter(a)-Counter(b))
@lru_cache(None)
def subs(g,minimum=2):
 c=Counter(g); items=sorted(c.items())
 return tuple(tuple(v for (v,m),n in zip(items,ns) for _ in range(n)) for ns in product(*(range(m+1) for v,m in items)) if sum(ns)>=minimum)

def target_groups(w,targets):
 items=sorted(Counter(w).items()); cut=len(items)//2
 def half(it):
  return [(sum(v*n for (v,m),n in zip(it,ns)),tuple(v for (v,m),n in zip(it,ns) for _ in range(n))) for ns in product(*(range(m+1) for v,m in it))]
 aa=half(items[:cut]); bb=defaultdict(list)
 for s,g in half(items[cut:]): bb[s].append(g)
 ans={t:[] for t in set(targets)}
 for t in ans:
  for s,a in aa:
   for b in bb.get(t-s,()):
    if a or b: ans[t].append(a+b)
 return ans

@lru_cache(None)
def realizations(w,y):
 assert sum(w)==sum(y)
 cand=target_groups(w,y)
 # Increasing candidate count makes the exact-cover search small.
 yy=tuple(sorted(y,key=lambda t:(len(cand[t]),t)))
 out=set()
 def rec(i,left,gs):
  if i==len(yy):
   if not left: out.add(tuple(sorted(gs)))
   return
  if i==len(yy)-1:
   if sum(left)==yy[i] and left: out.add(tuple(sorted(gs+[left])))
   return
  for g in cand[yy[i]]:
   if le(g,left): rec(i+1,sub(left,g),gs+[g])
 rec(0,w,[])
 return tuple(sorted(out))

def groups(rs): return set(g for r in rs for c in r for g in subs(c))
def shape(g):
 c=Counter(g); out=[]
 for u,k in c.items():
  rem=sub(g,(u,)*k)
  if len(rem)<=1: out.append((u,k,rem[0] if rem else None))
 return out

def replace(w,y,u,k,v):
 g=tuple(sorted((u,)*k+(() if v is None else (v,))))
 return add(w,(u,)),add(sub(y,(sum(g),)),(2*u,sum(g)-u))

def c12(w,y,rs,M,u,k,v):
 g=tuple(sorted((u,)*k+(() if v is None else (v,))))
 c1=all(g in r and all(h.count(u)<=1 for h in subgroups(r,g)) for r in rs)
 typ={h for h in subs(g) if h.count(u)>=2}
 c2=not ({sum(h) for h in typ}&{sum(h) for h in M-typ})
 return c1,c2

def subgroups(r,g):
 rr=list(r); rr.remove(g); return rr

def candidates(w,y,rs,M):
 out=[]
 for g in rs[0]:
  for u,k,v in shape(g):
   if len(g)>=2:
    c1,c2=c12(w,y,rs,M,u,k,v)
    if c1 and c2: out.append((u,k,v))
 return sorted(set(out),key=str)

def c3(w,y,u,k,v):
 ww,yy=replace(w,y,u,k,v); rr=realizations(ww,yy)
 a=(u,u); b=tuple(sorted((u,)*(k-1)+(() if v is None else (v,))))
 bad=[]
 for r in rr:
  ss=list(r)
  for g in (a,b):
   if g in ss: ss.remove(g)
   else: bad.append(r); break
  else:
   if any(g.count(u)>1 for g in ss): bad.append(r)
 typ={h for h in subs(tuple(sorted((u,)*k+(() if v is None else (v,))))) if h.count(u)>=2}
 M=groups(rr)
 coll={sum(h) for h in M&typ}&{sum(h) for h in M-typ}
 return not bad and not coll,rr,bad,sorted(coll)

def splits(w,y,rs):
 assert len(y)==len(set(y))
 out=[]
 for mask in range(1,1<<(len(y)-1)):
  yy=tuple(y[i] for i in range(len(y)) if mask>>i&1)
  cs=[add(*(g for g in r if sum(g) in yy)) for r in rs]
  if len(set(cs))!=1: continue
  aa=tuple(tuple(g for g in r if sum(g) in yy) for r in rs)
  bb=tuple(tuple(g for g in r if sum(g) not in yy) for r in rs)
  common=groups(aa)&groups(bb)
  out.append((yy,cs[0],sorted(common,key=lambda g:(len(g),g))))
 return out

@lru_cache(None)
def low_partitions(c,rank):
 levels=[{c}]
 for d in range(rank):
  nxt=set()
  for z in levels[-1]:
   for i,j in combinations(range(len(z)),2):
    nxt.add(tuple(sorted(z[:i]+z[i+1:j]+z[j+1:]+(z[i]+z[j],))))
  levels.append(nxt)
 return levels

def rank_counts(rs,rank=3):
 total=[set() for _ in range(rank+1)]
 for r in rs:
  current=[{()}]+[set() for _ in range(rank)]
  for c in r:
   pp=low_partitions(c,rank)
   nxt=[set() for _ in range(rank+1)]
   for i in range(rank+1):
    for j in range(rank+1-i):
     nxt[i+j].update(add(a,b) for a in current[i] for b in pp[j])
   current=nxt
  for i in range(rank+1): total[i].update(current[i])
 return [len(a) for a in total]

def main(output_path="verified.json"):
 start=time.monotonic(); data={}
 f1=replace(W,y,8166,3,3551); f2=replace(W,y,9432,3,376)
 for name,(w,yy) in [('O',(W,y)),('F1',f1),('F2',f2)]:
  yy=tuple(sorted(yy)); rs=realizations(w,yy); M=groups(rs)
  print(name,'blocks',len(w),'targets',yy,'realizations',len(rs),'M',len(M),flush=True)
  for i,r in enumerate(rs): print(' R',i,[(sum(g),g) for g in sorted(r,key=sum)],flush=True)
  sf=not({sum(g) for g in M}&set(w)); reduced=all(any(sum(g)==t and len(g)>=2 for r in rs for g in r) for t in yy)
  print(' sum_free',sf,'reduced',reduced,'multiple_realizations',len(rs)>1,flush=True)
  cc=candidates(w,yy,rs,M); print(' C1_C2_all_k',cc,flush=True)
  for u,k,v in cc:
   ok,rr,bad,coll=c3(w,yy,u,k,v)
   print(' C3',(u,k,v),ok,'replacement_realizations',len(rr),'bad',len(bad),'collisions',coll,flush=True)
   for r in bad: print(' BAD',[(sum(g),g) for g in sorted(r,key=sum)],flush=True)
  sp=splits(w,yy,rs)
  print(' P1_splits',len(sp),'all_common_group',all(z[2] for z in sp),flush=True)
  for sy,sw,common in sp: print(' SPLIT',sy,'common_count',len(common),'witness',common[0] if common else None,flush=True)
  print(' ranks_0_to_3',rank_counts(rs),flush=True)
  data[name]={'w':w,'y':yy,'rs':rs,'M':sorted(M)}
 with open(output_path,'w') as f: json.dump(data,f)
 print('elapsed_seconds',round(time.monotonic()-start,3))
 print('peak_rss_bytes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__': main()
