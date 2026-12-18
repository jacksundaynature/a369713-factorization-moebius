"""Exact rank-four relation enumeration, including all proper-fiber equations."""
import sys, os, json, time, signal, resource
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'prev'))
from engine import Pair, partitions, subsets
from relations import compositions, vector, rref, witness, included
from itertools import permutations, product
from collections import Counter
from functools import lru_cache

@lru_cache(maxsize=30000)
def equal_systems(f,g,d,n):
    out=set()
    for h in set(permutations(g)):
        rows=tuple(tuple(a-b for a,b in zip(vector(u,d),vector(v,d))) for u,v in zip(f,h))
        # A row of one sign in successive-difference coordinates is impossible.
        if any(any(s:=tuple(sum(row[j:]) for j in range(d))) and (min(s)>=0 or max(s)<=0) for row in rows):
            continue
        rr=rref(rows)
        if witness(rr,d,n) is not None:out.add(rr)
    return tuple(out)

@lru_cache(maxsize=20000)
def proper_systems(f,d,n):
    content=tuple(sorted(x for g in f for x in g));out=set()
    for h in partitions(content):
        if len(h)!=len(f) or any(len(g)<2 for g in h) or h==f:continue
        out.update(equal_systems(f,h,d,n))
    return tuple(out)

def signature(p):
    vals=sorted(set(p.w));mp={v:i for i,v in enumerate(vals)}
    group=lambda g:tuple(mp[x] for x in g)
    rs=tuple(sorted(tuple(sorted(group(g) for g in r)) for r in p.realizations))
    fibers={}
    for f in p.families():
        if sum(len(g)-1 for g in f)!=3:continue
        fibers.setdefault(p.evaluate(f),[]).append(tuple(sorted(group(g) for g in f)))
    nontrivial=tuple(sorted(tuple(sorted(fs)) for fs in fibers.values() if len(fs)>1))
    return (tuple(Counter(p.w)[v] for v in vals),rs,nontrivial)

def enumerate_base(w,e,stats):
    d=max(w)+1;n=len(w);k=len(e)
    top=set()
    for h in partitions(w):
        if len(h)==k and all(len(g)>=2 for g in h):top.update(equal_systems(e,h,d,n))
    done={()};queue=[()]
    for space in queue:
        x=witness(space,d,n)
        p=Pair(tuple(x[i] for i in w),tuple(sum(x[i] for i in g) for g in e))
        if not p.reduced or not p.sumfree:
            stats['rejected_sumfree']+=1;continue
        stats['admissible_spaces']+=1
        yield p,space
        more=set(top)
        inv={v:i for i,v in enumerate(x)}
        for f in p.families():
            if sum(len(g)-1 for g in f)==3 and len(f)>1:
                af=tuple(sorted(tuple(inv[v] for v in g) for g in f))
                more.update(proper_systems(af,d,n))
        for sy in more:
            if included(sy,space):continue
            sp=rref(space+sy)
            if sp in done:continue
            done.add(sp)
            if witness(sp,d,n) is not None:queue.append(sp)
        stats['spaces_tried']+=len(more)


def main(n,start=0,stop=None):
    t=time.monotonic();records=[];seen=set();stats=Counter();base=0
    for mult in compositions(n):
        w=tuple(i for i,m in enumerate(mult) for _ in range(m))
        for e in partitions(w):
            if len(e)!=n-4 or any(len(g)<2 for g in e):continue
            b=base;base+=1
            if b<start or (stop is not None and b>=stop):continue
            stats['base_realizations']+=1
            for p,space in enumerate_base(w,e,stats):
                key=signature(p)
                if key in seen:continue
                seen.add(key)
                records.append(dict(w=p.w,y=p.y,key=key))
            if stats['base_realizations']%25==0:
                print('PROGRESS',n,b,'records',len(records),'elapsed',round(time.monotonic()-t,3),flush=True)
    out=dict(n=n,start=start,stop=stop,stats=dict(stats),records=records,elapsed=round(time.monotonic()-t,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    name=f'enum-{n}-{start}-{stop}.json'
    with open(name,'w') as f:json.dump(out,f)
    print('RESULT',json.dumps({k:v for k,v in out.items() if k!='records'}),'records',len(records),flush=True)
if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(TimeoutError('19 minute wall limit')))
    signal.alarm(1140)
    main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 0,int(sys.argv[3]) if len(sys.argv)>3 else None)
