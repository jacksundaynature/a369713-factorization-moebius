"""Exact low-rank interval catalog using binary merges; no external data inputs."""
import sys, json, time, signal
from collections import Counter, defaultdict
from itertools import permutations, product
from functools import lru_cache
sys.dont_write_bytecode=True
sys.path.insert(0,'research/codex/REQ-183')
from topology import Poset, bottom, bits, intparts

@lru_cache(None)
def canonical(rows,n):
    # Permute columns within degree classes, then sort rows. This is exact
    # bipartite graph isomorphism with the two ranks preserved.
    m=len(rows)
    adj=[r<<m for r in rows]+[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(n)]
    def refine(cells):
        while True:
            masks=[sum(1<<i for i in c) for c in cells];new=[]
            for cell in cells:
                groups=defaultdict(list)
                for v in cell:groups[tuple(bin(adj[v]&mask).count('1') for mask in masks)].append(v)
                new.extend(tuple(groups[k]) for k in sorted(groups))
            new=tuple(new)
            if new==cells:return cells
            cells=new
    def visit(cells):
        cells=refine(cells)
        choices=[(len(c),i,c) for i,c in enumerate(cells) if len(c)>1 and c[0]>=m]
        if not choices:
            order=[c[0]-m for c in cells if c[0]>=m]
            return tuple(sorted(sum((r>>j&1)<<k for k,j in enumerate(order)) for r in rows))
        _,i,cell=min(choices)
        # Identical columns are interchangeable in every continuation.
        seen=set();answers=[]
        for v in cell:
            if adj[v] in seen:continue
            seen.add(adj[v]);rest=tuple(x for x in cell if x!=v)
            answers.append(visit(cells[:i]+((v,),rest)+cells[i+1:]))
        return min(answers)
    return (m,n,visit((tuple(range(m)),tuple(range(m,m+n)))))

def components(rows,n):
    remaining=(1<<(len(rows)+n))-1; ans=[]
    while remaining:
        todo=remaining&-remaining; seen=0
        while todo:
            bit=todo&-todo;todo^=bit
            if seen&bit:continue
            seen|=bit;i=bit.bit_length()-1
            neigh=(rows[i]<<len(rows)) if i<len(rows) else sum(1<<j for j,r in enumerate(rows) if r>>(i-len(rows))&1)
            todo|=neigh&~seen
        ans.append(bin(seen).count("1"));remaining&=~seen
    return sorted(ans)

def scan(shape,catalog):
    start=time.monotonic();P=Poset(bottom(shape));c2=Counter();c3=Counter();bad=[]
    for i in range(P.N):
        for j in bits(P.up[i]):
            r=P.rank[j]-P.rank[i]
            if r==2:c2[bin(P.interval(i,j)).count("1")]+=1
            elif r==3:
                mid=P.interval(i,j);a=[x for x in bits(mid) if P.rank[x]==P.rank[i]+1]
                b=[x for x in bits(mid) if P.rank[x]==P.rank[i]+2]
                rows=tuple(sorted(sum(1<<k for k,y in enumerate(b) if P.up[x]>>y&1) for x in a))
                key=canonical(rows,len(b));ks=str(key);c3[ks]+=1
                if ks not in catalog:
                    cc=components(key[2],key[1]);e=sum(bin(x).count("1") for x in key[2])
                    catalog[ks]=dict(a=key[0],b=key[1],rows=key[2],edges=e,mu=key[0]+key[1]-e-1,components=cc,shape=shape,lower=P.p[i],upper=P.p[j])
                if len(catalog[ks]['components'])>1 and not bad:bad=[dict(lower=P.p[i],upper=P.p[j],type=ks)]
    return dict(shape=shape,nodes=P.N,rank2=dict(c2),rank3_count=sum(c3.values()),rank3_types=len(c3),bad=bad,seconds=time.monotonic()-start)

if __name__=='__main__':
    signal.alarm(1100)
    tag=sys.argv[1];catalog={}
    if tag=='small':shapes=[s for n in range(1,11) for s in intparts(n) if min(s)>=2]+[(1,)*n for n in range(1,6)]+[(2,1,1),(3,1,1),(2,2,1),(2,1,1,1),(3,2,1)]
    elif tag=='one':shapes=[(n,) for n in range(11,29)]
    elif tag=='two':shapes=[(n-b,b) for n in range(11,17) for b in range(2,n//2+1)]
    else:shapes=[tuple(map(int,s.split(','))) for s in sys.argv[2:]]
    for s in shapes:
        result=scan(s,catalog)
        with open('local_'+tag+'.jsonl','a') as f:f.write(json.dumps(result)+'\n')
        with open('catalog_'+tag+'.json','w') as f:json.dump(catalog,f,indent=2)
        print(s,result['nodes'],result['rank2'],result['rank3_count'],'types',len(catalog),'bad',bool(result['bad']),'sec',round(result['seconds'],2),flush=True)
