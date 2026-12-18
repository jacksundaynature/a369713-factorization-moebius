"""Six-parameter family retaining the two realization patterns of Example 9.8."""
import random,json,signal
from collections import Counter
from engine import Pair
from search import scan

def family(seed,attempts):
 rng=random.Random(seed);ct=Counter();seen=set()
 for it in range(attempts):
  ct['parameter_draws']+=1
  u=rng.randint(12,70)
  a=rng.randint(max(1,u//4),max(2,u//2))
  b=rng.randint(max(1,u//4),max(2,u//2))
  c=rng.randint(max(1,u//4),max(2,u//2))
  d=rng.randint(max(1,u//2),max(2,3*u//4))
  e=rng.randint(max(1,u//2),max(2,3*u//4))
  f=b-e+c+d;g=2*u-c-d;h=a+u-b;i=a+b+u-e;j=2*u-b+e-c-d
  vals=(a,b,c,d,e,f,g,h,i,j)
  if min(vals)<=0 or u in vals:continue
  w=tuple(sorted((a,a,b,c,d,e,f,h,u,u,u,i,g,j)))
  y=tuple(sorted((b+h,e+i,a+f+g,a+c+d+j,3*u)))
  if (w,y) in seen:continue
  seen.add((w,y));ct['positive_unique']+=1
  p=Pair(w,y)
  if not p.reduced or not p.sumfree:continue
  ct['sumfree']+=1
  cs=p.conditions((u,)*3)
  if cs[:2]!=(True,True):continue
  assert not cs[2]
  ct['C1_C2_not_C3']+=1;ct['rho_ge_3']+=len(p.realizations)>=3
  yield f'parameters-{it}',w,y
  q=p.replace((u,)*3);yield f'parameters-{it}-split',q.w,q.y
 print('PARAMETERS',json.dumps(dict(ct)),flush=True)
 json.dump(dict(ct),open(f'c3-parameters-{seed}-{attempts}.json','w'))
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--attempts',type=int,default=4000);ap.add_argument('--seed',type=int,default=279);a=ap.parse_args()
 signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
 scan(family(a.seed,a.attempts),f'c3-family-{a.seed}-{a.attempts}',12000)
