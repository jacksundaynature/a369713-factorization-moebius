import sys, functools, itertools, random
sys.argv=['x']
from verify7 import column_to
def poscount(nu,w):
    a=len(nu); nu=tuple(sorted(nu)); w=tuple(sorted(w))
    @functools.lru_cache(None)
    def f(q,prev):
        if q==w: return 1
        if prev>=0:
            Q=list(q); Q[prev]-=1
        tot=0
        for i in range(a):
            if q[i]+1>w[i]: continue
            if i+1<a and q[i+1]==q[i]: continue
            if prev>=0 and i<prev:
                if not all(Q[t]==Q[i]+1 for t in range(i+1,prev+1)): continue
            r=list(q); r[i]+=1
            tot+=f(tuple(r),i)
        return tot
    return f(nu,-1)
random.seed(3); bad=n=0
cache={}
for _ in range(60):
    a=random.randint(2,3)
    w=tuple(sorted(random.randint(3,7) for _ in range(a)))
    nu=tuple(sorted(random.randint(2,x) for x in w))
    if sum(w)>21: continue
    if w not in cache: cache[w]=column_to(tuple(sorted(w,reverse=True)))
    K=sum(w); x=tuple(sorted(list(nu),reverse=True))+tuple([1]*(K-sum(nu)))
    exact=cache[w].get(x,0)
    pc=poscount(nu,w); n+=1
    if abs(exact)!=pc: bad+=1; print("diff",nu,w,exact,pc)
print(n,bad)
