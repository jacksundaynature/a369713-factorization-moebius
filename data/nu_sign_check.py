import functools,sys
sys.setrecursionlimit(100000)
def nu(a,b):
    bot=tuple(sorted([(1,0)]*a+[(0,1)]*b)); top=((a,b),)
    @functools.lru_cache(None)
    def above(v):
        s=set()
        for i in range(len(v)):
            for j in range(i+1,len(v)):
                if i>0 and v[i]==v[i-1]: continue
                w=list(v); x=w.pop(j); y=w.pop(i); w.append((x[0]+y[0],x[1]+y[1])); w=tuple(sorted(w))
                if w not in s: s.add(w); s|=above(w)
        return frozenset(s)
    @functools.lru_cache(None)
    def mu(v):
        return 1 if v==top else -sum(mu(w) for w in above(v))
    return mu(bot)
for L in range(2,14):
    for a in range(L//2 + L%2, L-1):
        b=L-a
        if b<2: continue
        v=nu(a,b); pred=(-1)**(L+1)
        flag='' if v==0 or (v>0)==(pred>0) else '  <-- sign violates (-1)^(Omega+1)'
        print(L,(a,b),v,flag); sys.stdout.flush()
