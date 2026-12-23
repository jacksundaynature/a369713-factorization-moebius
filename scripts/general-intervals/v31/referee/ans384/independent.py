"""Exact checks from the definitions; no author code or imports."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import pickle
import sys
import time

HERE = Path(__file__).resolve().parent

DATA = {
    'U2A': ([19,25,50,56,71,90,101,139]+[159]*3+[161]*4+
             [167,174,181,222,254,270,286,309], [391,434,454,463,527,532,734]),
    'U2B': ([20,55,100,141,147,150,168,179,196,214,242,249,253]+
             [269]*4+[286]*5+[305,340], [537,538,572,577,633,753,777,878]),
    'U1A': ([15,26,27,31,54,59]+[62]*3+[63]*2+[70,74,112,114,171],
             [131,190,200,256,288]),
    'U1B': ([2,27,30,41,47,51,54,67]+[69]*4+[84]*3+[87,88],
             [137,138,158,168,208,213]),
}

def family(gs):
    return tuple(sorted(g for g in gs if len(g) >= 2))

def subgroups(g, minimum=2):
    counts = sorted(Counter(g).items())
    for ns in product(*(range(n+1) for _, n in counts)):
        h = tuple(v for (v,_),n in zip(counts,ns) for _ in range(n))
        if len(h) >= minimum:
            yield h

def realizations(w, ys):
    values = sorted(Counter(w).items())
    targets = set(ys)
    buckets = defaultdict(list)
    def subsets(i, total, h):
        if i == len(values):
            if total in targets:
                buckets[total].append(tuple(h))
            return
        v,n = values[i]
        for k in range(min(n,(max(targets)-total)//v)+1):
            subsets(i+1,total+k*v,h+[v]*k)
    subsets(0,0,[])
    print('candidate subsets', {y:len(buckets[y]) for y in sorted(targets)}, flush=True)
    ys = sorted(ys, key=lambda y: (len(buckets[y]),y))
    out = set()
    def visit(i, remaining, gs):
        if i == len(ys):
            if not +remaining:
                out.add(family(gs))
            return
        for h in buckets[ys[i]]:
            hc = Counter(h)
            if all(remaining[v] >= n for v,n in hc.items()):
                visit(i+1, remaining-hc, gs+[h])
    visit(0,Counter(w),[])
    return sorted(out)

@lru_cache(None)
def partitions(g):
    """All partitions of a multiset, by inserting one occurrence at a time."""
    if not g:
        return ((),)
    a,tail = g[0],g[1:]
    out = set()
    for blocks in partitions(tail):
        out.add(tuple(sorted(blocks+((a,),))))
        for i,b in enumerate(blocks):
            out.add(tuple(sorted(blocks[:i]+blocks[i+1:]+(tuple(sorted(b+(a,))),))))
    return tuple(sorted(out))

@lru_cache(None)
def local_families(g):
    return tuple(sorted({family(p) for p in partitions(g)}))

def branch(r):
    out = {()}
    for g in r:
        out = {family(f+h) for f in out for h in local_families(g)}
    return out

def lower_covers(f):
    out = set()
    for i,g in enumerate(f):
        for p in partitions(g):
            if len(p) == 2:
                out.add(family(f[:i]+f[i+1:]+family(p)))
    return out

def signature(f, w):
    remaining = Counter(w)
    for g in f:
        remaining.subtract(g)
    return tuple(sorted([v for v,n in remaining.items() for _ in range(n)]+[sum(g) for g in f]))

def rank(f):
    return sum(len(g)-1 for g in f)

def build(name):
    w,ys = DATA[name]
    assert sum(w) == sum(ys)
    rs = realizations(w,ys)
    print(name,'W size',len(w),'rank',len(w)-len(ys),'reduced',not set(w)&set(ys),flush=True)
    for i,r in enumerate(rs):
        print('R',i,r,flush=True)
    groups = set(h for r in rs for g in r for h in subgroups(g))
    bad = sorted((h,sum(h)) for h in groups if sum(h) in set(w))
    print('groups',len(groups),'sum-free violations',bad,flush=True)
    bs = [branch(r) for r in rs]
    ds = set().union(*bs)
    print('branch sizes',[len(b) for b in bs],'families',len(ds),flush=True)
    if len(bs) == 2:
        print('branch intersection',sorted(bs[0]&bs[1]),flush=True)
    fibers = defaultdict(list)
    for f in ds:
        fibers[signature(f,w)].append(f)
    nontrivial = [v for v in fibers.values() if len(v)>1]
    print('interval size',len(fibers),'nontrivial fibers',len(nontrivial),flush=True)
    for fs in nontrivial:
        print('fiber',sorted(fs),flush=True)
    ranks=Counter(rank(f) for f in ds)
    print('rank distribution',sorted(ranks.items()),flush=True)
    with (HERE/(name+'.pickle')).open('wb') as stream:
        pickle.dump(dict(w=w,ys=ys,rs=rs,bs=bs,ds=ds),stream)

if __name__ == '__main__':
    started=time.monotonic()
    build(sys.argv[1])
    print('elapsed seconds',time.monotonic()-started,flush=True)
