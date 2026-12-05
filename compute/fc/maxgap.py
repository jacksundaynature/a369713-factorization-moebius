import sys, functools
def run(a,n):
    # returns max gap occurring along any complete fixed walk (only states that can reach the end)
    @functools.lru_cache(None)
    def reach(q,prev):
        if all(x==n for x in q): return True
        if prev>=0:
            Q=list(q); Q[prev]-=1
        for i in range(a):
            if q[i]>=n: continue
            if i+1<a and q[i+1]==q[i]: continue
            if prev>=0 and i<prev:
                if not all(Q[t]==Q[i]+1 for t in range(i+1,prev+1)): continue
            r=list(q); r[i]+=1
            if reach(tuple(r),i): return True
        return False
    seen=set(); best=0; spread=0
    stack=[(tuple([0]*a),-1)]
    while stack:
        q,prev=stack.pop()
        if (q,prev) in seen: continue
        seen.add((q,prev))
        if not reach(q,prev): continue
        best=max(best,max([q[t+1]-q[t] for t in range(a-1)]+[0])); spread=max(spread,q[-1]-q[0])
        if all(x==n for x in q): continue
        if prev>=0:
            Q=list(q); Q[prev]-=1
        for i in range(a):
            if q[i]>=n: continue
            if i+1<a and q[i+1]==q[i]: continue
            if prev>=0 and i<prev:
                if not all(Q[t]==Q[i]+1 for t in range(i+1,prev+1)): continue
            r=list(q); r[i]+=1
            stack.append((tuple(r),i))
    return best,spread
for a in range(2,7):
    print(a,[ (n,)+run(a,n) for n in (6,8,10)],flush=True)
