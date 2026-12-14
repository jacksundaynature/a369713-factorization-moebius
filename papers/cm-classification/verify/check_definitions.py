"""Small independent checks; no homology claim is inferred from face counts."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

def canon(blocks):
    return tuple(sorted(blocks))

def merge_successors(p):
    out = set()
    for i, j in combinations(range(len(p)), 2):
        out.add(canon([b for k, b in enumerate(p) if k not in (i, j)] +
                      [tuple(a+b for a,b in zip(p[i],p[j]))]))
    return out

@lru_cache(None)
def packs(p,q):
    if not p:
        return not q
    b, rest = p[-1], p[:-1]
    for target in set(q):
        if all(x<=y for x,y in zip(b,target)):
            residual=tuple(y-x for x,y in zip(b,target))
            bins=list(q); bins.remove(target)
            if any(residual): bins.append(residual)
            if packs(rest,canon(bins)): return True
    return False

def interval(u,v):
    seen={u}; todo=[u]
    while todo:
        for w in merge_successors(todo.pop()):
            if w not in seen and packs(w,v):
                seen.add(w);todo.append(w)
    return sorted(seen,key=lambda p:(-len(p),p))

def bottom(shape):
    return canon(tuple(int(j==i) for j in range(len(shape)))
                 for i,n in enumerate(shape) for _ in range(n))

def face_counts(nodes):
    counts=[]; ending=[]
    for j,p in enumerate(nodes):
        dp=[1]
        for i,q in enumerate(nodes[:j]):
            if packs(q,p):
                for k,c in enumerate(ending[i]):
                    if len(dp)<=k+1: dp.append(0)
                    dp[k+1]+=c
        ending.append(dp)
        for k,c in enumerate(dp):
            if len(counts)<=k: counts.append(0)
            counts[k]+=c
    return counts

def partitions(n,m=None):
    if n==0:
        yield ();return
    for a in range(min(n,m or n),0,-1):
        for tail in partitions(n-a,a): yield (a,)+tail

def contained(a,b):
    return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))

def statuses(s):
    c=tuple(x for x in s if x>1)
    z=any(contained(c,m) for m in [(14,),(7,3),(3,3,3)])
    q=all(x==2 for x in c) or any(contained(c,m) for m in
          [(14,),(8,3),(3,3,3),(4,4),(4,2,2)])
    cl=any(contained(c,m) for m in [(14,),(7,3),(3,3,2)])
    return ['Y' if t else 'N' for t in (z,q,z,cl)]

def main():
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    specs=[
        ('4_4',bottom((4,4)),((2,2),(2,2))),
        ('4_2_2',bottom((4,2,2)),((2,1,1),(2,1,1))),
        ('2_2_2_2',bottom((2,2,2,2)),((1,1,1,1),(1,1,1,1))),
        ('8_2',canon([(1,0)]*4+[(2,0)]*2+[(0,1)]*2),((4,1),(4,1))),
        ('15',canon([(1,)]*3+[(2,)]*3+[(3,)]*2),((7,),(8,))),
        ('9_2',canon([(1,0),(2,0),(2,0),(3,0),(0,1),(1,1)]),((4,0),(2,1),(3,1)))
    ]
    data={}
    for name,u,v in specs:
        ns=interval(canon(u),canon(v));f=face_counts(ns[1:-1])
        data[name]={'elements':len(ns),'f':f,'euler':-1+sum((-1)**k*x for k,x in enumerate(f))}
    upper=canon([(1,0,0),(0,1,0),(1,1,0),(0,0,1)])
    data['false_upper']={'elements':len(interval(upper,((2,2,1),)))}
    # Construct all hook partitions independently: choose the a-content of
    # the unique b-block, then an ordinary partition of the remaining a's.
    hook=sorted({canon([(j,1)]+[(a,0) for a in rest])
                 for j in range(5) for rest in partitions(4-j)},
                key=lambda p:(-len(p),p))
    assert hook==interval(bottom((4,1)),((4,1),)) and len(hook)==12
    mu={}
    for z in hook:
        mu[z]=1 if z==bottom((4,1)) else -sum(v for y,v in mu.items() if packs(y,z))
    stated=[
        ([(1,0)]*4+[(0,1)],1), ([(2,0),(1,0),(1,0),(0,1)],-1),
        ([(1,1),(1,0),(1,0),(1,0)],-1), ([(3,0),(1,0),(0,1)],0),
        ([(2,0),(2,0),(0,1)],0), ([(2,1),(1,0),(1,0)],1),
        ([(1,1),(2,0),(1,0)],1), ([(4,0),(0,1)],0),
        ([(3,1),(1,0)],-1), ([(1,1),(3,0)],0),
        ([(2,1),(2,0)],-1), ([(4,1)],1)]
    assert mu=={canon(z):v for z,v in stated}
    data['hook_4_1']=[{'element':z,'mu':v} for z,v in stated]
    rows=[];counts=[]
    for n in range(1,11):
        ss=list(partitions(n));tot=[0]*4
        for s in ss:
            result=statuses(s)
            rows.append('| '+str(n)+' | $('+','.join(map(str,s))+')$ | '+' | '.join(result)+' |')
            tot=[a+(b=='Y') for a,b in zip(tot,result)]
        counts.append([n,len(ss)]+tot)
    Path('shape_table.md').write_text('| $n$ | Shape | CM over $\\mathbb Z$ | CM over $\\mathbb Q$ | Shellable | CL |\n|---:|---|:---:|:---:|:---:|:---:|\n'+'\n'.join(rows)+'\n')
    data['counts']=counts
    Path('definition_checks.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data,indent=2))
    print('PASS definitions: raw faces, examples, hook incidence, and 138 shapes')

if __name__=='__main__': main()
