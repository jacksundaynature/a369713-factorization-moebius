"""Fresh exact source recurrence, using exhaustive assignments, not scan matrices.
Derived by subtracting upper-set Mobius sums after joining two pure units.
"""
from functools import lru_cache
from itertools import product,permutations
import json,time
@lru_cache(None)
def parts(n):
 if n==0:return ((),)
 out=[]
 for q in parts(n-1):
  out.append(q+((n-1,),))
  for i in range(len(q)):out.append(q[:i]+(q[i]+(n-1,),)+q[i+1:])
 return tuple(out)
def groupings(p):
 out={}
 for blocks in parts(len(p)):
  r=tuple(sorted((sum(p[i][0] for i in block),sum(p[i][1] for i in block)) for block in blocks))
  out.setdefault(len(r),set()).add(r)
 return out
@lru_cache(None)
def survivors(p):
 gr=groupings(p);cand=set()
 for k,rs in gr.items():
  for r in rs:
   for eps in product((0,1),repeat=k):
    q=tuple(sorted((v[0]+e,v[1]) for v,e in zip(r,eps)))
    cand.add((q,sum(eps)))
 out=[]
 for q,h in cand:
  bad=False
  if h>=2:
   for dest in set(permutations(q)):
    if bad:break
    for r in gr[len(q)]:
     if all(v[1]==w[1] and v[0]<=w[0] for v,w in zip(r,dest)) and any(w[0]-v[0]>=2 for v,w in zip(r,dest)):
      bad=True;break
  if not bad and not(q==p and h==0):out.append((q,h))
 return tuple(out)
@lru_cache(None)
def f(p,a):
 if len(p)==1:return (-1)**a
 return -sum(f(q,a-h) for q,h in survivors(p) if h<=a)
if __name__=='__main__':
 t0=time.time(); vals=[]
 for a in range(25):
  vals.append(f(((0,1),)*4,a))
  print(a,vals[-1],f.cache_info(),round(time.time()-t0,2),flush=True)
 expected=json.load(open('a4_exact.json'))['nu_0_24']
 assert vals==expected
 out={'nu_row4_0_24':vals,'method':'upper-set subtraction, exhaustive core partitions and bin assignments','cache_f':str(f.cache_info()),'cache_survivors':str(survivors.cache_info()),'seconds':time.time()-t0}
 open('a4_nu.json','w').write(json.dumps(out,indent=2)+'\n')
