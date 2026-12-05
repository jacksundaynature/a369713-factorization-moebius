import sys, itertools, functools
sys.setrecursionlimit(10000)
@functools.lru_cache(None)
def packs(items, bins):
    # items, bins: sorted tuples desc
    if not items: return True
    it=items[0]; rest=items[1:]
    seen=set()
    for j,b in enumerate(bins):
        if b>=it and b not in seen:
            seen.add(b)
            nb=list(bins); nb[j]-=it
            if packs(rest, tuple(sorted(nb,reverse=True))): return True
    return False
def M(nu, v):
    """mu_N(nu, v^a), nu = sorted tuple desc of parts in [2..v], a=len(nu)"""
    return _M(tuple(sorted(nu,reverse=True)), v)
@functools.lru_cache(None)
def _M(nu, v):
    a=len(nu)
    if a==0: return 1
    if any(p>v for p in nu): return 0
    nv=sum(1 for p in nu if p==v); nv1=sum(1 for p in nu if p==v-1)
    if nv or nv1:
        if nv1>=2: return 0
        rest=tuple(p for p in nu if p<v-1)
        return (-1)**nv1 * _M(rest, v)
    # all parts <= v-2: A-trick valid (nu + 2 packs: some part <= v-2 takes the 2)
    from collections import Counter
    c=Counter(nu); keys=sorted(c)
    total=0
    for xs in itertools.product(*[range(c[p]+1) for p in keys]):
        if not any(xs): continue
        y=[]
        for p,x in zip(keys,xs): y+= [p+1]*x + [p]*(c[p]-x)
        y=tuple(sorted(y,reverse=True))
        if any(p>v for p in y): continue
        if packs(tuple(sorted(list(nu)+[2],reverse=True)), y): continue
        total+=_M(y,v)
    return -total
if __name__=="__main__":
    for v in range(4,11):
        print(v,[M((2,)*a,v) for a in range(1,int(sys.argv[1])+1)],flush=True)
