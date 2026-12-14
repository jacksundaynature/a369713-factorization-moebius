"""Independent occurrence-packing audit of the three double-colour failures."""
from functools import lru_cache
from itertools import product
from collections import Counter
import json,sys,time,pathlib
sys.dont_write_bytecode=True
@lru_cache(None)
def partitions(s):
    bs=[b for b in product(*(range(x+1) for x in s)) if any(b)];ans=[]
    def go(rem,k,p):
        if not any(rem):ans.append(tuple(p));return
        for i in range(k,len(bs)):
            b=bs[i]
            if all(x<=y for x,y in zip(b,rem)):go(tuple(y-x for x,y in zip(b,rem)),i,p+[b])
    go(s,0,[]);return tuple(ans)
@lru_cache(None)
def refs(p):
    a={()}
    for b in p:a={tuple(sorted(x+y)) for x in a for y in partitions(b)}
    return frozenset(a)
@lru_cache(None)
def le(p,q):
    if len(p)<len(q):return False
    if len(p)==len(q):return p==q
    src=tuple(sorted(p,key=lambda b:(-sum(b),b)))
    @lru_cache(None)
    def f(i,slots):
        if i==len(src):return not slots
        b=src[i];prev=None
        for j,c in enumerate(slots):
            if c==prev:continue
            prev=c
            if all(x<=y for x,y in zip(b,c)):
                z=tuple(y-x for x,y in zip(b,c));nxt=slots[:j]+slots[j+1:]+((z,) if any(z) else ())
                if f(i+1,tuple(sorted(nxt))):return True
        return False
    return f(0,tuple(sorted(q)))
def lifts(p,k):
    rows=[]
    def f(i,n1,n2,acc):
        if i==len(p):
            if n1==n2==0:rows.append(tuple(sorted(acc)))
            return
        b=p[i];r=b[k]
        for x in range(r+1):
            y=r-x
            if x<=n1 and y<=n2:f(i+1,n1-x,n2-y,acc+[b[:k]+b[k+1:]+(x,y)])
    f(0,1,1,[]);return set(rows)
def tau(p):return tuple(sorted(b[:-2]+(b[-1],b[-2]) for b in p))
def euler(ps):
    # Synthetic bottom and top, with ps the open part.
    ps=sorted(ps,key=lambda p:(-len(p),p));mu=[]
    for j,p in enumerate(ps):mu.append(-1-sum(mu[i] for i in range(j) if mu[i] and le(ps[i],p)))
    return -1-sum(mu)
def bottom(s):return tuple(sorted(tuple(int(i==j) for i in range(len(s))) for j,n in enumerate(s) for _ in range(n)))
cases=[('12_2',tuple([(1,0)]*6+[(2,0)]*3+[(0,1)]*2),((5,1),(7,1)),1,5),('8_2_2',bottom((8,2,2)),((2,1,0),(3,0,1),(3,1,1)),2,1),('5_4_4_2',tuple([(0,1,0,0)]*2+[(1,1,0,0)]*2+[(0,0,1,0)]*2+[(1,0,1,0)]*2+[(0,0,0,1),(1,0,0,1)]),tuple([(1,1,1,0)]*3+[(1,1,0,1),(1,0,1,1)]),3,1)]
if __name__ == "__main__":
    rows=[]
    for name,u,v,k,expected in cases:
        start=time.monotonic();u=tuple(sorted(u));v=tuple(sorted(v));ps=sorted((p for p in refs(v) if le(u,p)),key=lambda p:(-len(p),p));mu=[];rc=Counter();rs=Counter()
        for j,p in enumerate(ps):
            val=1 if not j else -sum(mu[i] for i in range(j) if mu[i] and le(ps[i],p));mu.append(val);r=len(u)-len(p);rc[r]+=1;rs[r]+=val
        assert mu[-1]==expected
        opens=ps[1:-1];sp=set().union(*(lifts(p,k) for p in opens));fixed={p for p in sp if tau(p)==p};ex=euler(sp);ef=euler(fixed);assert (ex+ef)%2==0;eq=(ex+ef)//2
        # Find a concrete edge having more than one orbit of lifted comparable pairs.
        edge=None
        for i,p in enumerate(opens):
            if edge:break
            for q in opens[i+1:]:
                if not le(p,q):continue
                pairs={(a,b) for a in lifts(p,k) for b in lifts(q,k) if le(a,b)}
                orb={min((a,b),(tau(a),tau(b))) for a,b in pairs}
                if len(orb)>1:edge=dict(p=p,q=q,chain_lift_orbits=len(orb),lifts=sorted(orb));break
        row=dict(name=name,u=u,v=v,rank=len(u)-len(v),N=len(ps),mu=mu[-1],rank_counts=dict(rc),rank_sums=dict(rs),split_open_elements=len(sp),fixed_open_elements=len(fixed),split_euler=ex,fixed_euler=ef,quotient_euler=eq,correction=mu[-1]-eq,ambiguous_edge=edge,seconds=time.monotonic()-start)
        rows.append(row);print(name,{k:row[k] for k in ['N','mu','split_euler','fixed_euler','quotient_euler','correction','seconds']},flush=True)
        pathlib.Path('split_corrections.json').write_text(json.dumps(rows,indent=2));le.cache_clear();refs.cache_clear();partitions.cache_clear()
