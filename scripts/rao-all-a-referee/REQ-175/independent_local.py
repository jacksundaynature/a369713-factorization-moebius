"""Exact local tests from NOTES definitions; no author-code imports.

Elements are (canonical tuple of (red, blue) blocks, flag).  Our explicit
descriptor convention is F, then R, then A, then M, in ascending slot order.
At each child we use its own canonical slots (not parent-relative slots).
"""
import argparse
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product, combinations
import json
import random
import resource
import signal
import time

SHAPES = ((3,), (2, 1), (1, 1, 1))

def canonical(blocks, flag):
    return tuple(sorted(blocks, key=lambda b: (-b[1], b[0]))), flag

def valid(x):
    b, f = x
    return all(r >= 0 and (r, c) != (0, 3) for r, c in b) and sum(z == (1, 1) for z in b) <= 1

def weight(x):
    return sum(r for r, c in x[0]) + 2*x[1]

def rank(x):
    return 3 + sum(r for r, c in x[0]) + x[1] - len(x[0])

@lru_cache(None)
def assignments(src, dst):
    return tuple(p for p in product(range(len(dst)), repeat=len(src))
                 if tuple(sum(c for c, j in zip(src, p) if j == k)
                          for k in range(len(dst))) == dst)

@lru_cache(50000)
def lower_vectors(x, dst):
    return tuple(tuple(sum(r for (r,c),j in zip(x[0],p) if j == k)
                       for k in range(len(dst)))
                 for p in assignments(tuple(c for r,c in x[0]), dst))

@lru_cache(500000)
def le(x, y):
    if weight(x) > weight(y):
        return False
    for lo in lower_vectors(x, tuple(c for r,c in y[0])):
        spare = tuple(r-l for (r,c),l in zip(y[0],lo))
        if min(spare) >= 0 and (x[1] <= y[1] or max(spare) >= 2):
            return True
    return False

@lru_cache(None)
def compositions(total, n):
    if total < 0:
        return ()
    if n == 1:
        return ((total,),)
    return tuple((i,)+v for i in range(total+1) for v in compositions(total-i,n-1))

def direct_covers(x, a):
    """Enumerate all rank-one upper elements by surjections and red capacity."""
    out = set()
    for dst in SHAPES:
        for fy in (0,1):
            total = rank(x)+1-3-fy+len(dst)
            for lo in lower_vectors(x,dst):
                for add in compositions(total-sum(lo),len(dst)):
                    y = canonical(tuple((r+d,c) for r,d,c in zip(lo,add,dst)),fy)
                    if valid(y) and weight(y) <= a and le(x,y):
                        out.add(y)
    return out

def moves(x, a):
    b,f = x
    raw = []
    if not f:
        raw.append((('F',), (b,1)))
    for kind,delta in (('R',1),('A',2)):
        if kind == 'A' and not f:
            continue
        for i,(r,c) in enumerate(b):
            bb = list(b)
            bb[i] = (r+delta,c)
            raw.append(((kind,i),canonical(bb,0 if kind == 'A' else f)))
    for i,j in combinations(range(len(b)),2):
        bb = [v for k,v in enumerate(b) if k not in (i,j)]
        bb.append((b[i][0]+b[j][0],b[i][1]+b[j][1]))
        raw.append((('M',i,j),canonical(bb,f)))
    seen = set()
    ans = []
    for desc,y in raw:
        if valid(y) and weight(y) <= a and y not in seen:
            ans.append((desc,y))
            seen.add(y)
    return tuple(ans)

def candidates(u,v,a):
    out = set()
    for dst in SHAPES:
        for fy in (0,1):
            def lowers(x):
                ans = set()
                for lo in lower_vectors(x,dst):
                    if not x[1] or fy:
                        ans.add(lo)
                    if x[1]:
                        for k in range(len(dst)):
                            ans.add(tuple(r+2*(j==k) for j,r in enumerate(lo)))
                return ans
            for lu,lv in product(lowers(u),lowers(v)):
                lo = tuple(max(r,s) for r,s in zip(lu,lv))
                variants = [lo]
                if dst == (3,) and lo == (0,):
                    variants = [(1,)]
                if dst == (1,1,1):
                    ones = [i for i,r in enumerate(lo) if r==1]
                    if len(ones)>1:
                        variants = [tuple(2 if r==1 and i!=keep else r for i,r in enumerate(lo)) for keep in ones]
                for red in variants:
                    y = canonical(tuple(zip(red,dst)),fy)
                    if weight(y)<=a:
                        assert valid(y)
                        out.add(y)
    return out

def pattern(x,a,cd=4,cs=6):
    b,f = x
    r = tuple(r for r,c in b)
    s = a-weight(x)
    clip = lambda v,c: max(-c,min(v,c))
    if len(b)==3:
        g,h = r[1]-r[0],r[2]-r[1]
        return ('D',f,tuple(clip(v,cd) for v in r+(g,h,g+h)),
                tuple(clip(v,cs) for v in (s,g-s,h-s,g+h-s)))
    return ('J' if len(b)==2 else 'U', f, tuple(clip(v,cd) for v in r),(clip(s,cs),))

@lru_cache(2048)
def signature(x,a):
    atoms = moves(x,a)
    assert set(y for d,y in atoms)==direct_covers(x,a)
    children = [moves(y,a) for d,y in atoms]
    for (_,y),covers in zip(atoms,children):
        assert set(z for d,z in covers)==direct_covers(y,a)
    p3 = tuple(tuple(tuple(le(u,z) for d,z in cov) for cov in children) for d,u in atoms)
    p4 = []
    for i,(_,u) in enumerate(atoms):
        for j in range(i+1,len(atoms)):
            v = atoms[j][1]
            cc = candidates(u,v,a)
            assert cc and all(le(u,c) and le(v,c) for c in cc)
            p4.append((i,j,frozenset(tuple(le(z,c) for d,z in children[j]) for c in cc)))
            p4.append((j,i,frozenset(tuple(le(z,c) for d,z in children[i]) for c in cc)))
    return tuple(d for d,y in atoms), tuple(tuple(d for d,z in cov) for cov in children),p3,tuple(p4)

def inventory(a):
    for dst in SHAPES:
        for f in (0,1):
            for total in range(max(0,a-2*f)+1):
                for red in compositions(total,len(dst)):
                    x = canonical(tuple(zip(red,dst)),f)
                    if tuple(r for r,c in x[0]) == red and valid(x) and weight(x)<=a:
                        yield x

def small_check(n):
    counts = Counter()
    for a in range(1,n+1):
        xx = list(inventory(a))
        for x in xx:
            upper = [y for y in xx if y!=x and le(x,y)]
            brute = {y for y in upper if not any(z!=y and le(z,y) for z in upper)}
            assert brute == direct_covers(x,a) == {y for d,y in moves(x,a)}
            counts['states'] += 1
            for u,v in combinations(brute,2):
                cc = candidates(u,v,a)
                common = [y for y in xx if le(u,y) and le(v,y)]
                assert all(le(u,c) and le(v,c) for c in cc)
                assert all(any(le(c,y) for c in cc) for y in common)
                mins = {y for y in common if not any(z!=y and le(z,y) for z in common)}
                assert mins <= cc
                counts['atom_pairs'] += 1
                counts['common_upper_bounds'] += len(common)
    return dict(counts)

def random_pairs(n, seed):
    rng = random.Random(seed)
    seen32 = {pattern(x,a) for a in range(1,33) for x in inventory(a)}
    buckets = defaultdict(dict)
    # Include boundaries and broad saturated regions, without reading type data.
    for _ in range(400000):
        shape = rng.choices(SHAPES,(1,2,7))[0]
        f = rng.randrange(2)
        if len(shape)==3:
            r0 = rng.choice(list(range(9))+[rng.randrange(40)])
            g,h = (rng.choice(list(range(10))+[rng.randrange(80)]) for _ in range(2))
            red = (r0,r0+g,r0+g+h)
            ss = [rng.randrange(121),rng.randrange(10)]
            ss += [q+rng.randrange(-8,9) for q in (g,h,g+h)]
            s = rng.choice(ss)
        else:
            red = tuple(rng.choice(list(range(10))+[rng.randrange(100)]) for _ in shape)
            s = rng.choice([rng.randrange(10),rng.randrange(121)])
        x = canonical(tuple(zip(red,shape)),f)
        a = weight(x)+s
        if s<0 or not 1<=a<=120 or not valid(x) or s+f+len(shape)-1<=2:
            continue
        key=pattern(x,a)
        if a not in buckets[key] or rng.random()<0.1:
            buckets[key][a]=x
    old = [k for k,b in buckets.items() if len(b)>1 and k in seen32]
    new = [k for k,b in buckets.items() if len(b)>1 and k not in seen32]
    assert old and new
    count = Counter()
    used = set()
    distinct_states = set()
    max_a = 0
    for i in range(n):
        keys = new if i<n//2 else old
        key = rng.choice(keys)
        aa = rng.sample(list(buckets[key]),2)
        x,y = (buckets[key][a] for a in aa)
        sx,sy = signature(x,aa[0]),signature(y,aa[1])
        if sx != sy:
            print(json.dumps({'FAIL':i,'x':x,'a':aa[0],'y':y,'a2':aa[1],'type':key,'fields':[j+1 for j in range(4) if sx[j]!=sy[j]]}),flush=True)
            raise AssertionError('same-type disagreement')
        count['pairs']+=1
        count['unseen_at_32_pairs'] += key not in seen32
        count['shape_'+key[0]]+=1
        used.add(key)
        distinct_states.update(((x,aa[0]),(y,aa[1])))
        max_a=max(max_a,*aa)
        if (i+1)%500==0:
            print(json.dumps({'progress':i+1}),flush=True)
    return dict(count,seed=seed,distinct_types=len(used),distinct_states=len(distinct_states),
                available_unseen_types=len(new),available_old_types=len(old),max_a=max_a,failures=0)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--small',type=int,default=0)
    parser.add_argument('--pairs',type=int,default=0)
    parser.add_argument('--seed',type=int,default=175)
    args=parser.parse_args()
    signal.alarm(840)
    start=time.monotonic()
    if args.small:
        print(json.dumps({'small':args.small,'result':small_check(args.small)}),flush=True)
    if args.pairs:
        print(json.dumps({'random':random_pairs(args.pairs,args.seed)}),flush=True)
    print(json.dumps({'elapsed_seconds':round(time.monotonic()-start,3),
                      'maxrss_bytes_macos':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}),flush=True)
