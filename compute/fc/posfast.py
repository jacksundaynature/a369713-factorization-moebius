import sys, functools
from math import factorial
sys.setrecursionlimit(100000)
def count(a,n):
    @functools.lru_cache(None)
    def f(q,prev):
        if all(x==n for x in q): return 1
        if prev>=0:
            Q=list(q); Q[prev]-=1  # config before last move (sorted order preserved)
        tot=0
        for i in range(a):
            if q[i]>=n: continue
            if i+1<a and q[i+1]==q[i]: continue
            if prev>=0 and i<prev:
                if not all(Q[t]==Q[i]+1 for t in range(i+1,prev+1)): continue
            r=list(q); r[i]+=1
            tot+=f(tuple(r),i)
        return tot
    return f(tuple([0]*a),-1)
a=int(sys.argv[1]); N=int(sys.argv[2])
prev=None
for n in range(2,N+1):
    c=count(a,n)
    rr=c/prev if prev else 0
    print(a,n,c,round(rr,4), round(rr/(a**a/factorial(a)),4) if prev else '',flush=True); prev=c
