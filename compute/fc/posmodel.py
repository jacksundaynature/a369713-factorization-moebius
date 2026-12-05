import sys, functools
def count(a,n):
    # single moves: particle j must be top of its block; descent (prev j, next i<j) allowed iff
    # in config before the j-move: q[i+1]==...==q[j]==q[i]+1 (and j top of block)
    @functools.lru_cache(None)
    def f(q,prev,qprev):
        # q: current config (sorted asc), prev: index of last moved particle (or -1), qprev: config before last move
        if all(x==n for x in q): return 1
        tot=0
        for i in range(a):
            if q[i]>=n: continue
            if i+1<a and q[i+1]==q[i]: continue  # must be top of block
            if prev>=0 and i<prev:
                j=prev; Q=qprev
                if not all(Q[t]==Q[i]+1 for t in range(i+1,j+1)): continue
            r=list(q); r[i]+=1
            tot+=f(tuple(r),i,q)
        return tot
    return f(tuple([0]*a),-1,None)
for a in range(2,int(sys.argv[1])+1):
    print(a,[count(a,n) for n in range(1,int(sys.argv[2])+1)],flush=True)
