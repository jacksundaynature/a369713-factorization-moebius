"""Independent labeled-set-partition reconstruction against relation census."""
from itertools import combinations_with_replacement
from collections import defaultdict,Counter
from functools import lru_cache
import json,time,resource
from engine import Pair,isomorphism
from classify import relation_key,freeze,classify

@lru_cache(None)
def labeled(n):
    if n==0:return ((),)
    result=[]
    for p in labeled(n-1):
        result.append(p+((n-1,),))
        for i,g in enumerate(p):result.append(p[:i]+(g+(n-1,),)+p[i+1:])
    return tuple(result)

def run(lo,hi):
    start=time.monotonic();counts=Counter();covered=set();classes=set()
    data=json.load(open('rank3-census.json'));keys={freeze(r['key']) for r in data['records']}
    for n in range(2,7):
        for w in combinations_with_replacement(range(lo,hi+1),n):
            allp=defaultdict(set)
            for p in labeled(n):
                if not 1<=n-len(p)<=3 or any(len(c)==1 for c in p):continue
                r=tuple(sorted(tuple(sorted(w[i] for i in c)) for c in p))
                y=tuple(sorted(map(sum,r)))
                if set(y)&set(w):continue
                allp[y].add(r)
            for y,rr in allp.items():
                # Independent sum-free check using subsets of occurrences.
                if any(sum(c[i] for i in range(len(c)) if bits>>i&1) in w for r in rr for c in r for bits in range(1,1<<len(c)) if bin(bits).count("1")>=2):continue
                p=Pair(w,y)
                assert set(p.realizations)==rr
                assert p.sumfree and p.reduced
                key=relation_key(p);assert key in keys
                # Reconstruct every interval element from labeled refinements
                # of each realized class, independently of engine.partitions.
                nodes=set()
                def rec(r,i,z):
                    if i==len(r):nodes.add(tuple(sorted(z)));return
                    c=r[i]
                    for part in labeled(len(c)):
                        rec(r,i+1,z+tuple(sum(c[j] for j in b) for b in part))
                for r in rr:rec(r,0,())
                assert nodes==set(p.poset().nodes)
                counts['intervals']+=1;counts['rho_ge_2']+=len(rr)>1
                covered.add(key);classes.add(classify(p,data)['tilde_class'])
    out=dict(range=[lo,hi],counts=dict(counts),relation_types_covered=len(covered),tilde_classes_covered=len(classes),elapsed_seconds=round(time.monotonic()-start,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print(json.dumps(out),flush=True);return out
if __name__=='__main__':
    outs=[run(1,8),run(11,18)]
    with open('census-crosscheck.json','w') as f:json.dump(outs,f)
