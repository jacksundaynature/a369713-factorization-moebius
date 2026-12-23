"""Independent finite verification for REQ-386; no author modules."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
import pickle
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def canon(items):
    return tuple(sorted(items))

def submultisets(g):
    c = Counter(g)
    vals = sorted(c)
    for ns in product(*(range(c[v] + 1) for v in vals)):
        yield tuple(v for v, n in zip(vals, ns) for _ in range(n))

@lru_cache(None)
def partitions(g):
    """All multiset partitions, including singleton blocks, by insertion."""
    if not g:
        return ((),)
    a, rest = g[0], g[1:]
    out = set()
    for p in partitions(rest):
        out.add(canon(p + ((a,),)))
        for i, b in enumerate(p):
            out.add(canon(p[:i] + p[i+1:] + (canon(b + (a,)),)))
    return tuple(sorted(out))

def realizations(W, targets):
    vals = sorted(set(W))
    bounds = tuple(W.count(v) for v in vals)
    candidates = {}
    for target in sorted(set(targets)):
        found = []
        def rec(i, left, counts):
            if i == len(vals):
                if left == 0:
                    found.append(tuple(counts))
                return
            for n in range(min(bounds[i], left // vals[i]) + 1):
                rec(i+1, left-n*vals[i], counts+[n])
        rec(0, target, [])
        candidates[target] = found
    # Rarest target first makes the exact-cover search small.
    order = sorted(targets, key=lambda t: (len(candidates[t]), t))
    out = set()
    def cover(i, remaining, classes):
        if i == len(order):
            if not any(remaining):
                out.add(canon(classes))
            return
        for c in candidates[order[i]]:
            if all(a <= b for a,b in zip(c, remaining)):
                g = tuple(v for v,n in zip(vals,c) for _ in range(n))
                cover(i+1, tuple(b-a for a,b in zip(c,remaining)), classes+(g,))
    cover(0, bounds, ())
    return sorted(out), {str(t):len(cs) for t,cs in candidates.items()}

def definitions(side):
    if side == 'A':
        W = canon([5,48,66]+[69]*3+[88,95]+[96]*4+[102,113,116,136,182,184,221,225,257,301,403])
        y = (237,346,365,432,510,614,629)
        R1 = ((96,96,96,96,48),(66,69,102),(69,184,257),(69,95,182),(88,225,301),(5,221,403),(113,116,136))
        R0 = ((69,69,69,225),(48,96,221),(66,96,184),(5,96,136),(96,113,301),(95,116,403),(88,102,182,257))
    else:
        W = canon([5,12,47,56,68,85,97,152,170,176]+[192]*4+[198]*5+[206,212,250,292,324])
        y = (271,384,396,447,459,466,569,918)
        R1 = ((198,198),(198,198,198,324),(68,192,206),(5,192,250),(85,192,292),(97,170,192),(12,47,212),(56,152,176))
        R0 = ((192,192),(192,192,12),(47,198,324),(5,68,198),(56,198,212),(97,152,198),(85,176,198),(170,206,250,292))
    return W,y,canon(map(canon,R1)),canon(map(canon,R0))

def prepare(side):
    W,y,R1,R0 = definitions(side)
    rs, nc = realizations(W,y)
    assert rs == sorted([R1,R0]), rs
    groups = sorted({g for R in rs for c in R for g in submultisets(c) if len(g)>=2})
    gi = {g:i for i,g in enumerate(groups)}
    assert all(sum(g) not in W for g in groups)
    assert all(len(c)>=2 for R in rs for c in R)
    branches=[]
    for R in (R1,R0):
        fs = {()}
        for c in R:
            local = {canon(gi[b] for b in p if len(b)>=2) for p in partitions(c)}
            fs = {canon(f+h) for f in fs for h in local}
        branches.append(fs)
    both = branches[0]&branches[1]
    families = sorted(branches[0]|branches[1])
    splits=[]
    for g in groups:
        pairs=set()
        for a in submultisets(g):
            if not a or len(a)==len(g):
                continue
            remainder = tuple((Counter(g)-Counter(a)).elements())
            pairs.add(canon(gi[b] for b in (a,canon(remainder)) if len(b)>=2))
        splits.append(sorted(pairs))
    data = dict(W=W,y=y,R1=R1,R0=R0,groups=groups,gi=gi,families=families,branches=branches,splits=splits)
    with (ROOT/f'{side}.pkl').open('wb') as f:
        pickle.dump(data,f,pickle.HIGHEST_PROTOCOL)
    print(json.dumps(dict(side=side,W_size=len(W),rank=len(W)-len(y),candidate_classes=nc,
        realizations=rs,groups=len(groups),branch_sizes=list(map(len,branches)),
        common_families=[[groups[i] for i in f] for f in sorted(both)],families=len(families),
        reduced=True,sum_free=True)),flush=True)

def load(side):
    with (ROOT/f'{side}.pkl').open('rb') as f:
        return pickle.load(f)

def equivalence(side):
    d=load(side)
    vals=sorted(set(d['W']))
    vi={v:i for i,v in enumerate(vals)}
    codes=[sum(1<<(4*vi[v]) for v in g) for g in d['groups']]
    sums=[sum(g) for g in d['groups']]
    seen={}
    collisions=[]
    ranks=Counter()
    # Sum-freeness, already verified, makes (content, group sums) an exact signature.
    for f in d['families']:
        key=(sum(codes[i] for i in f), canon(sums[i] for i in f))
        if key in seen:
            collisions.append((seen[key],f))
        else:
            seen[key]=f
        ranks[sum(len(d['groups'][i])-1 for i in f)]+=1
    expected={canon(d['gi'][g] for g in d[R]) for R in ('R1','R0')}
    assert len(collisions)==1 and set(collisions[0])==expected, collisions
    print(json.dumps(dict(side=side,interval_elements=len(seen),equivalence_collisions=collisions,
                          family_rank_counts=dict(sorted(ranks.items())))),flush=True)

if __name__=='__main__':
    start=time.monotonic()
    {'prepare':prepare,'equivalence':equivalence}[sys.argv[1]](sys.argv[2])
    print('elapsed_seconds',round(time.monotonic()-start,3),flush=True)
