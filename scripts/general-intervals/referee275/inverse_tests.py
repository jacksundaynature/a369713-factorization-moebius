"""Exact inverse moves and an exhaustive small scalar test of confluence."""
from verify import *
from itertools import combinations_with_replacement
import json,time,resource

@lru_cache(None)
def inverse_moves(w,y):
 rs=realizations(w,y);M=groups(rs)
 if not rs or {sum(g) for g in M}&set(w): return ()
 out=set(); cy=Counter(y)
 for u,m in Counter(w).items():
  if cy[2*u]==0: continue
  for k in (3,4):
   if m<k+1: continue
   for v in [None]+sorted(set(w)-{u}):
    other=(k-1)*u+(v or 0)
    targets=(2*u,other)
    if not le(targets,y): continue
    sw=sub(w,(u,));sy=add(sub(y,targets),(k*u+(v or 0),))
    sr=realizations(sw,sy)
    if not sr: continue
    sm=groups(sr)
    if {sum(g) for g in sm}&set(sw): continue
    if not all(c12(sw,sy,sr,sm,u,k,v)): continue
    # c3 re-enumerates the given target, including its sum-separation condition.
    if c3(sw,sy,u,k,v)[0]: out.add((sw,sy))
 return tuple(sorted(out))

@lru_cache(None)
def terminals(w,y):
 moves=inverse_moves(w,y)
 if not moves: return frozenset({(w,y)})
 return frozenset(z for ww,yy in moves for z in terminals(ww,yy))

def all_partitions(w):
 states={()}
 for x in w:
  nxt=set()
  for r in states:
   nxt.add(tuple(sorted(r+((x,),))))
   for i,g in enumerate(r): nxt.add(tuple(sorted(r[:i]+r[i+1:]+(add(g,(x,)),))))
  states=nxt
 return states

def run():
 start=time.monotonic()
 for filename in ('verified.json','smaller_verified.json'):
  d=json.load(open(filename))
  for label in ('O','F1','F2'):
   w=tuple(d[label]['w']);y=tuple(d[label]['y']);moves=inverse_moves(w,y)
   print(filename,label,'inverse_moves',len(moves),'terminal_counts',len(terminals(w,y)),'terminal_block_counts',sorted(len(z[0]) for z in terminals(w,y)),flush=True)
 counts=Counter();fail=[];example=None
 for n in range(2,10):
  for w in combinations_with_replacement(range(1,5),n):
   by=defaultdict(list)
   for r in all_partitions(w): by[tuple(sorted(map(sum,r)))].append(r)
   for y,rs in by.items():
    # In a sum-free interval reducedness is equivalent to y being disjoint from W.
    if set(y)&set(w): continue
    M=groups(rs)
    if {sum(g) for g in M}&set(w): continue
    counts['intervals']+=1
    mm=inverse_moves(w,y)
    if mm: counts['with_inverse']+=1
    if len(mm)>1:
     counts['branching']+=1
     if example is None: example=(w,y,mm)
    tt=terminals(w,y)
    if len(tt)>1: fail.append((w,y,sorted(tt)));counts['nonconfluent']+=1
   # These caches are just an optimization, not an accumulating database.
   if realizations.cache_info().currsize>10000: realizations.cache_clear()
   if subs.cache_info().currsize>20000: subs.cache_clear()
  print('completed_n',n,'counts',dict(counts),flush=True)
 print('first_branch',example,flush=True)
 print('failures',fail[:3],flush=True)
 print('elapsed_seconds',round(time.monotonic()-start,3));print('peak_rss_bytes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__': run()
