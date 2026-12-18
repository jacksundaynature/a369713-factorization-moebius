"""Complete rank <= 3 realization-relation enumeration over exact rational cones."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from math import gcd,lcm
import json,time,signal,resource
from engine import Pair,Poset,partitions,subsets,isomorphism,shape,subgroups_remove

@lru_cache(maxsize=30000)
def rref(rows):
    a=[list(map(F,row)) for row in rows if any(row)]
    if not a:return ()
    n=len(a[0]);i=0
    for j in range(n):
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i];v=a[i][j];a[i]=[x/v for x in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                v=a[k][j];a[k]=[x-v*y for x,y in zip(a[k],a[i])]
        i+=1
        if i==len(a):break
    return tuple(tuple(row) for row in a[:i])

def reduce_row(row,rows):
    a=list(map(F,row))
    for r in rows:
        j=next(i for i,v in enumerate(r) if v)
        v=a[j]
        if v:a=[x-v*y for x,y in zip(a,r)]
    return tuple(a)

def included(rows,span):return all(not any(reduce_row(row,span)) for row in rows)

@lru_cache(maxsize=30000)
def witness(rows,d,n):
    # x_j = t_0 + ... + t_j. Strict ordered positivity is t_j>0.
    a=tuple(tuple(sum(row[j:]) for j in range(d)) for row in rows)
    rays=[]
    for size in range(1,min(d,len(a)+1)+1):
        for ss in combinations(range(d),size):
            equations=tuple(tuple(row[j] for j in ss)+(F(0),) for row in a)+(tuple([F(1)]*size+[F(1)]),)
            rr=rref(equations)
            if len(rr)!=size or any(not any(row[:-1]) and row[-1] for row in rr):continue
            sol=[F(0)]*size;ok=True
            for row in rr:
                j=next((j for j,v in enumerate(row[:-1]) if v),None)
                if j is None:ok=False;break
                sol[j]=row[-1]
            if not ok or any(x<0 for x in sol):continue
            ray=[F(0)]*d
            for j,x in zip(ss,sol):ray[j]=x
            den=lcm(*(x.denominator for x in ray));ir=tuple(int(x*den) for x in ray)
            if ir not in rays:rays.append(ir)
    if not rays or any(not any(v[j]>0 for v in rays) for j in range(d)):return None
    # Turn the rays back into block values. Large base avoids every unforced
    # bounded additive equality by leading-term domination.
    rays=[tuple(sum(ray[:j+1]) for j in range(d)) for ray in rays]
    base=2*n*d*max(max(ray) for ray in rays)+1
    x=tuple(sum(ray[j]*base**i for i,ray in enumerate(rays)) for j in range(d))
    assert all(x[i]<x[i+1] for i in range(d-1)) and x[0]>0
    assert all(sum(v*z for v,z in zip(row,x))==0 for row in rows)
    return x

def compositions(n):
    if not n:yield ();return
    for k in range(1,n+1):
        for rest in compositions(n-k):yield (k,)+rest

def vector(g,d):
    c=Counter(g);return tuple(c[i] for i in range(d))

def systems(w,e):
    d=max(w)+1;k=len(e)
    choices=[r for r in partitions(w) if len(r)==k and all(len(g)>=2 for g in r)]
    systems={}
    for r in choices:
        for perm in set(permutations(r)):
            eq=rref(tuple(tuple(a-b for a,b in zip(vector(g,d),vector(h,d))) for g,h in zip(e,perm)))
            if witness(eq,d,len(w)) is not None:systems[eq]=True
    return choices,tuple(systems)

def relation_types(w,e):
    d=max(w)+1;n=len(w);choices,syss=systems(w,e)
    done={()};queue=[()]
    for space in queue:
        for sy in syss:
            if included(sy,space):continue
            sp=rref(space+sy)
            if sp in done:continue
            done.add(sp)
            if witness(sp,d,n) is not None:queue.append(sp)
    for space in queue:
        x=witness(space,d,n)
        p=Pair(tuple(x[i] for i in w),tuple(sum(x[i] for i in g) for g in e))
        if not p.reduced or not p.sumfree:continue
        # In rank <=3 all proper quotient fibers are singletons.
        fs=p.families();counts=Counter(p.evaluate(f) for f in fs)
        assert all(z==p.y or c==1 for z,c in counts.items())
        yield p,space

def decorated(p):
    """A poset plus simple flags and multiplicity-labeled realization incidences.
    Isomorphism of these DAGs is exactly local gluing (Theorem 9.17).
    """
    pos=p.poset();nodes=list(pos.nodes);down=[set(s) for s in pos.down];ranks=list(pos.ranks)
    index={z:i for i,z in enumerate(nodes)}
    simple={p.evaluate((g,)):g for g in p.groups}
    colors=[(0,int(z in simple),0) for z in nodes]
    for ri,r in enumerate(p.realizations):
        incid=[]
        for g,m in sorted(Counter(r).items()):
            if len(g)<2:continue
            incid.append(len(nodes));nodes.append(('inc',ri,g));down.append({index[p.evaluate((g,))]});ranks.append(p.rank+1);colors.append((1,m,0))
        nodes.append(('real',ri));down.append(set(incid));ranks.append(p.rank+2);colors.append((2,0,0))
    return Poset(nodes,down,ranks,colors)

def normal_form(p):
    assert len(p.families())==len(p.poset().nodes)
    r=list(p.realizations[0]);new=[]
    for i,g in enumerate(r):
        sh=shape(g)
        if sh is not None:
            u,k,v=sh
            if all(h.count(u)<=1 for j,h in enumerate(r) if i!=j):
                h=list(g);h.remove(u);new.extend(((u,u),tuple(h)));continue
        new.append(g)
    r=new;new=[]
    for i,g in enumerate(r):
        c=Counter(g)
        if sorted(c.values())==[1,2] and all(sum((Counter(g)&Counter(h)).values())<2 for j,h in enumerate(r) if i!=j):
            u=next(x for x,n in c.items() if n==2);v=next(x for x,n in c.items() if n==1)
            new.extend(((u,u),tuple(sorted((u,v)))))
        else:new.append(g)
    vals=sorted({x for g in new for x in g});base=sum(map(len,new))+1;mp={x:base**i for i,x in enumerate(vals)}
    rr=[tuple(mp[x] for x in g) for g in new]
    return Pair(tuple(x for g in rr for x in g),tuple(map(sum,rr)))

class DSU:
    def __init__(self,n):self.p=list(range(n))
    def find(self,x):
        while x!=self.p[x]:self.p[x]=self.p[self.p[x]];x=self.p[x]
        return x
    def join(self,a,b):self.p[self.find(a)]=self.find(b)

def census(maxrank=3):
    t=time.monotonic();records=[];seen=set();stats=Counter()
    for rank in range(1,maxrank+1):
        for n in range(rank+1,2*rank+1):
            k=n-rank
            for mult in compositions(n):
                w=tuple(i for i,m in enumerate(mult) for _ in range(m))
                for e in partitions(w):
                    if len(e)!=k or any(len(g)<2 for g in e):continue
                    stats['base_realizations']+=1
                    for p,space in relation_types(w,e):
                        stats['feasible_presentations']+=1
                        # Isomorphism on underlying color labels is not assumed;
                        # this signature only discards literally identical data.
                        vals=sorted(set(p.w));mp={v:i for i,v in enumerate(vals)}
                        ar=tuple(sorted(tuple(sorted(tuple(mp[x] for x in g) for g in r)) for r in p.realizations))
                        key=(tuple(Counter(p.w)[v] for v in vals),ar)
                        if key in seen:continue
                        seen.add(key)
                        records.append((p,key))
            print('ENUM',rank,n,'records',len(records),'stats',dict(stats),flush=True)
    ps=[p for p,k in records];posets=[p.poset() for p in ps];decs=[decorated(p) for p in ps]
    dsu=DSU(len(ps));edges=[];iso_reps=defaultdict(list);iso_id=[];isos=0;tests=0
    for i,p in enumerate(ps):
        bucket=iso_reps[posets[i].profile];cl=None
        for j,c in bucket:
            tests+=1
            if isomorphism(posets[i],posets[j]) is not None:cl=c;break
        if cl is None:cl=isos;isos+=1;bucket.append((i,cl))
        iso_id.append(cl)
    # A spanning forest of certified moves suffices: if it already connects
    # every isomorphism class, omitted legal edges cannot change components.
    classes=defaultdict(list)
    for i,c in enumerate(iso_id):classes[c].append(i)
    nf={};glue_tests=0;norm_tests=0
    for c,ids in classes.items():
        for ii,i in enumerate(ids):
            for j in ids[:ii]:
                if dsu.find(i)==dsu.find(j):continue
                glue_tests+=1
                if isomorphism(decs[i],decs[j]) is not None:
                    dsu.join(i,j);edges.append((i,j,'i'));continue
                if len(ps[i].families())==len(posets[i].nodes) and len(ps[j].families())==len(posets[j].nodes):
                    if i not in nf:nf[i]=decorated(normal_form(ps[i]))
                    if j not in nf:nf[j]=decorated(normal_form(ps[j]))
                    norm_tests+=1
                    if isomorphism(nf[i],nf[j]) is not None:
                        dsu.join(i,j);edges.append((i,j,'iv-i-iv'))
    table=[]
    for rank in range(1,maxrank+1):
        ids=[i for i,p in enumerate(ps) if p.rank==rank]
        table.append(dict(rank=rank,presentations=len(ids),isomorphism_classes=len({iso_id[i] for i in ids}),move_components=len({dsu.find(i) for i in ids}),noninjective_presentations=sum(len(ps[i].families())!=len(posets[i].nodes) for i in ids)))
    splits=[ids for ids in classes.values() if len({dsu.find(i) for i in ids})>1]
    output=dict(stats=dict(stats),table=table,iso_tests=tests,glue_tests=glue_tests,normal_form_glue_tests=norm_tests,edges=edges,splits=splits,
      records=[dict(w=p.w,y=p.y,rank=p.rank,rho=len(p.realizations),profile=p.poset().profile,iso=iso_id[i],component=dsu.find(i),key=k) for i,(p,k) in enumerate(records)],
      elapsed_seconds=round(time.monotonic()-t,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with open('rank3-census.json','w') as f:json.dump(output,f)
    print('RESULT',json.dumps({k:v for k,v in output.items() if k not in ('records','edges')}),flush=True)
    print('EDGE_COUNTS',dict(Counter(e[2] for e in edges)),flush=True)
    return output

if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
    census()
