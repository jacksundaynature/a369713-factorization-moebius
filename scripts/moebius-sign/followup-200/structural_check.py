"""Check the graph reduction by exact bottom Mobius pushforward on upper ideals."""
from split_correction import partitions,le
from collections import defaultdict
from itertools import combinations
import json,pathlib,time,sys
# Import guard in split_correction is added by the task before this program runs.
def upper(w):
    seen={w};todo=[w]
    for p in todo:
        for i,j in combinations(range(len(p)),2):
            z=tuple(a+b for a,b in zip(p[i],p[j]));q=tuple(sorted(p[:i]+p[i+1:j]+p[j+1:]+(z,)))
            if q not in seen:seen.add(q);todo.append(q)
    return sorted(seen,key=lambda p:(-len(p),p))
def row(ps):
    mu=[]
    for j,p in enumerate(ps):mu.append(1 if not j else -sum(mu[i] for i in range(j) if mu[i] and le(ps[i],p)))
    return mu
def transform(w,c):
    n=len(w);d=len(w[0]);adj=[set() for _ in w];loop=set();
    for k in range(c,d):
        hit=[i for i,b in enumerate(w) if b[k]]
        if len(hit)==1:loop.add(hit[0])
        else:
            assert len(hit)==2
            a,b=hit;adj[a].add(b);adj[b].add(a)
    comps=[];seen=set()
    for i in range(n):
        if i in seen:continue
        todo=[i];seen.add(i)
        for a in todo:
            for b in adj[a]:
                if b not in seen:seen.add(b);todo.append(b)
        comps.append(todo)
    pairs=[q for q in comps if len(q)==2 and not any(i in loop for i in q)]
    marked=[i for q in comps if len(q)>=3 or any(j in loop for j in q) for i in q]
    # The core coordinates map to themselves; pair coordinates map to all parallel edges.
    mapping=[tuple(int(j==k) for j in range(d)) for k in range(c)]
    for a,b in pairs:mapping.append(tuple(0 if j<c else w[a][j] for j in range(d)))
    for i in marked:mapping.append(w[i])
    ww=[]
    for i,b in enumerate(w):
        z=[0]*len(mapping)
        if i in marked:z[c+len(pairs)+marked.index(i)]=1
        else:
            z[:c]=b[:c]
            for k,q in enumerate(pairs):
                if i in q:z[c+k]=1
        ww.append(tuple(z))
    def project(p):return tuple(sorted(tuple(sum(b[k]*mapping[k][j] for k in range(len(mapping))) for j in range(d)) for b in p))
    return tuple(sorted(ww)),project,len(pairs),len(marked)
extra=len(sys.argv)>1
rows=json.loads(pathlib.Path('structural_validation.json').read_text()) if extra else []
shapes=[((3,3,2,2),2)] if extra else [((3,2,2),1),((4,2,2),1),((3,3,2),2),((3,2,2,2),1)]
for sh,c in shapes:
    start=time.monotonic();num=0;pairs=0;tested=0
    for w in partitions(sh):
        ww,project,m,f=transform(w,c)
        if m==len(sh)-c:continue
        ps=upper(w);pp=upper(ww);mu=row(ps);mp=row(pp);pushed=defaultdict(int)
        for p,v in zip(pp,mp):pushed[project(p)]+=v
        assert {p:v for p,v in zip(ps,mu)}==dict(pushed),(sh,w)
        num+=1;pairs+=len(ps)-1;tested+=len(pp)-1
        le.cache_clear()
    rowout=dict(shape=sh,lower_endpoints=num,target_strict_intervals=pairs,source_strict_intervals=tested,seconds=time.monotonic()-start)
    rows.append(rowout);print(rowout,flush=True);pathlib.Path('structural_validation.json').write_text(json.dumps(rows,indent=2));partitions.cache_clear()
