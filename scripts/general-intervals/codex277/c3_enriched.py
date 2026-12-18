"""Attach three equal-sum pairs with a movable extra block to a C3-failing seed."""
import json,random,signal
from collections import Counter
from engine import Pair,sub
from search import SEEDS
from structured import scan_structured

def inputs(attempts=600,seed=280):
 rng=random.Random(seed);ct=Counter();seen=set()
 data=json.load(open('c3-family-279-6000.json'))
 roots=[(r['w'],r['y'],r['g']) for r in data['c3examples']]
 roots.append((SEEDS['9.8'][0],SEEDS['9.8'][1],(116,)*3))
 for it in range(attempts):
  ct['draws']+=1;w,y,g=roots[rng.randrange(len(roots))];p=Pair(w,y)
  pairs=[c for c in p.realizations[0] if len(c)==2]
  c=rng.choice(pairs);t=sum(c)
  qs=rng.sample(range(1,t//2),2)
  extra=sum(w)+4*t+1
  ww=tuple(w)+(qs[0],t-qs[0],qs[1],t-qs[1],extra)
  yy=sub(y,(t,))+(t,t,t+extra)
  ww=tuple(sorted(ww));yy=tuple(sorted(yy))
  if (ww,yy) in seen:continue
  seen.add((ww,yy));ct['unique']+=1;p=Pair(ww,yy)
  if not p.reduced or not p.sumfree:continue
  ct['sumfree']+=1
  cs=p.conditions(tuple(g))
  if cs[:2]!=(True,True):continue
  assert not cs[2];ct['C1_C2_not_C3']+=1
  ct['rho_ge_3']+=len(p.realizations)>=3
  yield f'enriched-{it}',ww,yy
  q=p.replace(tuple(g));yield f'enriched-{it}-split',q.w,q.y
 print('ENRICHMENT',json.dumps(dict(ct)),flush=True)
 json.dump(dict(ct),open('c3-enriched-draws.json','w'))
if __name__=='__main__':
 signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
 scan_structured(inputs(),'c3-enriched')
