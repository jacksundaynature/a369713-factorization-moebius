import sys, itertools, functools
from itertools import permutations
@functools.lru_cache(None)
def packs_mid(nu, y):
    # nu, y sorted tuples (desc); no sharing: bijection items->bins with item<=bin, and some bin with item+2<=bin
    a=len(nu)
    # greedy: sort both desc; feasibility of bijection with item<=bin: compare sorted
    # need existence of a matching where some pair has slack>=2
    for perm in set(permutations(range(a))):
        ok=True; slack=False
        for i,j in enumerate(perm):
            if nu[i]>y[j]: ok=False;break
            if y[j]-nu[i]>=2: slack=True
        if ok and slack: return True
    return False
def W(a,n):
    # signed count of paths from (0..0) to (n..n)
    from collections import Counter
    @functools.lru_cache(None)
    def f(nu):
        if all(p==n for p in nu): return 1
        c=Counter(nu); keys=sorted(c)
        tot=0
        for xs in itertools.product(*[range(c[p]+1) for p in keys]):
            if not any(xs): continue
            y=[]
            for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
            if max(y)>n: continue
            y=tuple(sorted(y,reverse=True))
            if packs_mid(nu,y): continue
            tot+=f(y)
        return -tot
    return f(tuple([0]*a))
if __name__=='__main__':
  a=int(sys.argv[1])
  prev=None
  for n in range(1,int(sys.argv[2])+1):
    w=W(a,n); print(a,n,w, round(abs(w/prev),4) if prev else '', flush=True); prev=w
