import sys, functools
def maxdrop(a,n):
    NEG=-10**9
    @functools.lru_cache(None)
    def f(q,prev,qprev):
        if all(x==n for x in q): return 0
        best=NEG
        for i in range(a):
            if q[i]>=n: continue
            if i+1<a and q[i+1]==q[i]: continue
            add=0
            if prev>=0 and i<prev:
                j=prev; Q=qprev
                if not all(Q[t]==Q[i]+1 for t in range(i+1,j+1)): continue
                add=j-i
            r=list(q); r[i]+=1
            v=f(tuple(r),i,q)
            if v>NEG: best=max(best,v+add)
        return best
    return f(tuple([0]*a),-1,None)
for a in range(2,7):
    print(a,[(n,maxdrop(a,n)) for n in range(2,8)],flush=True)
