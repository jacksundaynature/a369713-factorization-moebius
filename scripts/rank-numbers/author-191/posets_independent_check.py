"""Independent vector-partition generation and bin-packing order predicate.
Does not use merge-generated edges or closure from posets_compute.py.
"""
from functools import lru_cache
from itertools import product
import json, resource, time

@lru_cache(None)
def partitions(rem, minimum):
    if not any(rem):
        return ((),)
    out=[]
    for v in product(*(range(x+1) for x in rem)):
        if not any(v) or v<minimum: continue
        rest=tuple(x-y for x,y in zip(rem,v))
        for tail in partitions(rest,v): out.append((v,)+tail)
    return tuple(out)

def refines(p,q):
    if len(p)<len(q):return False
    # Assign whole blocks of p into capacities q, with symmetry reduction.
    p=tuple(sorted(p,key=lambda v:(sum(v),v),reverse=True))
    @lru_cache(None)
    def place(i, capacities):
        if i==len(p): return not capacities
        v=p[i]; seen=set()
        for j,c in enumerate(capacities):
            if c in seen:continue
            seen.add(c)
            if any(x>y for x,y in zip(v,c)):continue
            rem=tuple(y-x for x,y in zip(v,c))
            rest=capacities[:j]+capacities[j+1:]+((rem,) if any(rem) else ())
            if place(i+1,tuple(sorted(rest))):return True
        return False
    return place(0,tuple(sorted(q)))

def check(shape):
    start=time.monotonic()
    vertices=sorted(partitions(shape,(0,)*len(shape)),key=lambda p:(-len(p),p))
    mu=[]; sums=[0]*sum(shape)
    for i,q in enumerate(vertices):
        m=1 if i==0 else -sum(mu[j] for j,p in enumerate(vertices[:i]) if mu[j] and refines(p,q))
        mu.append(m);sums[sum(shape)-len(q)]+=m
    answer={'shape':shape,'vertices':len(vertices),'whitney_rank':sums,'mu_top':mu[-1],'seconds':time.monotonic()-start}
    if shape==(5,5):
        q=((2,2),(3,3));answer['witness_mu']=mu[vertices.index(q)]
        counts=[0]*8; sums_lower=[0]*8
        for i,p in enumerate(vertices):
            if p!=q and refines(p,q):
                r=sum(shape)-len(p);counts[r]+=1;sums_lower[r]+=mu[i]
        answer['witness_strict_lower_counts']=counts
        answer['witness_strict_lower_mu_sums']=sums_lower
        assert sum(sums_lower)==2
    print(json.dumps(answer),flush=True)
resource.setrlimit(resource.RLIMIT_CPU,(840,850))
for shape in [(3,1),(2,1,1),(5,5),(7,6)]:check(shape)
