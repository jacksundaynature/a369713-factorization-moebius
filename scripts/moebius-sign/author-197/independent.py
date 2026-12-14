"""Independent order: refinements of target blocks, never binary-merge reachability."""
from functools import lru_cache
from itertools import product
import json,sys,time,glob,math
sys.dont_write_bytecode=True
@lru_cache(None)
def partitions(shape):
 vec=[v for v in product(*(range(x+1) for x in shape)) if any(v)]
 out=[]
 def rec(rem,k,p):
  if not any(rem):out.append(tuple(p));return
  for i in range(k,len(vec)):
   v=vec[i]
   if all(a<=b for a,b in zip(v,rem)):rec(tuple(b-a for a,b in zip(v,rem)),i,p+[v])
 rec(shape,0,[])
 return tuple(out)
@lru_cache(None)
def refinements(p):
 ans={()}
 for b in p:ans={tuple(sorted(x+y)) for x in ans for y in partitions(b)}
 return frozenset(ans)
def full(s):
 p=sorted(partitions(s),key=lambda p:(-len(p),p));idx={v:i for i,v in enumerate(p)}
 down=[sorted(idx[q] for q in refinements(v) if q!=v) for v in p]
 bad=[0]*3;zero=[0]*3;col=[0]*len(p)
 for j in range(len(p)):
  for i in down[j]:col[i]=-1
  col[j]=1
  for i in reversed(down[j]):
   val=col[i];r=len(p[i])-len(p[j]);neg=val*(-1)**r<0
   for k in [0]+([1] if i==0 else [])+([2] if j==len(p)-1 else []):bad[k]+=neg;zero[k]+=not val
   if val:
    for h in down[i]:col[h]-=val
 expected=json.load(open('audit_'+'_'.join(map(str,s))+'.json'))
 assert len(p)==expected['N'] and sum(map(len,down))==expected['intervals']
 assert bad==[expected[k]['bad'] for k in 'ABC'],(s,bad)
 assert zero==[expected[k]['zero'] for k in 'ABC'],(s,zero)
 refinements.cache_clear();partitions.cache_clear()
 return dict(shape=s,N=len(p),intervals=sum(map(len,down)),bad=bad,zero=zero)
# Independent occurrence packing for witness filters.
@lru_cache(None)
def leq(p,q):
 if len(p)<len(q):return False
 if len(p)==len(q):return p==q
 src=sorted(p,key=lambda v:(-sum(v),v));target=tuple(sorted(q))
 @lru_cache(None)
 def rec(k,caps):
  if k==len(src):return not any(any(v) for v in caps)
  b=src[k];old=None
  for j,c in enumerate(caps):
   if c==old:continue
   old=c
   if all(x<=y for x,y in zip(b,c)):
    rem=tuple(y-x for x,y in zip(b,c));nxt=tuple(sorted(caps[:j]+caps[j+1:]+((rem,) if any(rem) else ())))
    if rec(k+1,nxt):return True
  return False
 return rec(0,target)
def witness(w):
 u=tuple(sorted(map(tuple,w['u'])));v=tuple(sorted(map(tuple,w['v'])))
 p=sorted([q for q in refinements(v) if leq(u,q)],key=lambda p:(-len(p),p));idx={q:i for i,q in enumerate(p)}
 mu={u:1};rankcounts={};ranksums={}
 for q in p[1:]:mu[q]=-sum(mu.get(z,0) for z in refinements(q) if z!=q)
 assert mu[v]==w['mu'],(w,mu[v]);assert len(u)-len(v)==w['rank']
 for q in p:
  r=len(u)-len(q);rankcounts[r]=rankcounts.get(r,0)+1;ranksums[r]=ranksums.get(r,0)+mu[q]
 ans=dict(**w,N=len(p),rankcounts=rankcounts,ranksums=ranksums)
 refinements.cache_clear();partitions.cache_clear();leq.cache_clear()
 return ans
if __name__=='__main__':
 start=time.monotonic();mode=sys.argv[1];out=[]
 if mode=='full':
  shapes=[tuple(map(int,s.split(','))) for s in sys.argv[2:]]
  for s in shapes:out.append(full(s));print(out[-1],flush=True)
 else:
  D=[json.load(open(p)) for p in glob.glob('audit_*.json')]
  def contains(s,t):return len(s)>=len(t) and all(a>=b for a,b in zip(s,t))
  seen=set()
  for prop in 'ABC':
   B=[d for d in D if d[prop]['bad']]
   for d in B:
    if any(e is not d and contains(d['shape'],e['shape']) for e in B):continue
    w=d[prop]['witnesses'][0];key=json.dumps(w,sort_keys=True)
    if key in seen:continue
    seen.add(key);res=witness(w);res['shape']=d['shape'];res['property']=prop;out.append(res);print(d['shape'],prop,'PASS',res['N'],res['mu'],flush=True)
 with open('independent_'+mode+'.json','w') as f:json.dump(dict(records=out,seconds=time.monotonic()-start),f,indent=2)
