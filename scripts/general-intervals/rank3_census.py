# parent's independent census: reduced sum-free intervals [W,y] of rank<=3, scalar values 1..N, from the definitions
import itertools, sys
from collections import Counter, defaultdict
def reals(W,y):
    out=set(); W=sorted(W); ys=sorted(y)
    def rec(rem, targets, acc):
        if not targets:
            if not rem: out.add(tuple(sorted(acc)))
            return
        t=targets[0]; seen=set()
        def sub(i, cur, s):
            if s==t:
                key=tuple(cur)
                if key in seen: return
                seen.add(key); r=list(rem)
                for x in cur: r.remove(x)
                rec(r, targets[1:], acc+[key]); return
            if s>t or i>=len(rem): return
            sub(i+1, cur+[rem[i]], s+rem[i])
            j=i+1
            while j<len(rem) and rem[j]==rem[i]: j+=1
            sub(j, cur, s)
        if rem: sub(0,[],0)
    rec(W, ys, []); return out
def setparts(c):
    c=list(c)
    if not c: yield []; return
    f=c[0]
    for n in range(len(c)):
        for rest in itertools.combinations(range(1,len(c)),n):
            blk=[f]+[c[i] for i in rest]; other=[c[i] for i in range(1,len(c)) if i not in rest]
            for p in setparts(other): yield [blk]+p
def elements(R):
    Z=set()
    for r in R:
        per=[set(tuple(sorted(sum(b) for b in p)) for p in setparts(c)) for c in r]
        for combo in itertools.product(*per):
            Z.add(tuple(sorted(x for t in combo for x in t)))
    return Z
def canon(W,y,R):
    Z=elements(R); n=len(W); rk=lambda z:n-len(z)
    r=n-len(y)
    if r==1: return ('chain2',)
    lv=defaultdict(list)
    for z in Z: lv[rk(z)].append(z)
    assert len(lv[0])==1 and len(lv[r])==1
    atoms=lv[1]
    if r==2: return ('r2',len(atoms))
    co=lv[2]
    inc=[frozenset(i for i,a in enumerate(atoms) if reals(a,c)) for c in co]
    # also check every coatom below top and atoms above bottom (true by construction)
    best=None
    for p in itertools.permutations(range(len(atoms))):
        key=tuple(sorted(tuple(sorted(p[i] for i in s)) for s in inc))
        if best is None or key<best: best=key
    return ('r3',len(atoms),best)
N=int(sys.argv[1]); classes=defaultdict(dict); cnt=Counter(); multi=Counter(); cache={}
for n in range(2,7):
    for W in itertools.combinations_with_replacement(range(1,N+1),n):
        ys=set()
        for k in range(max(1,n-3),n):           # |y|=k, rank n-k in 1..3
            pass
        # enumerate y via set partitions of W into classes of size>=2
        for p in setparts(list(W)):
            if any(len(b)<2 for b in p) or not (1<=n-len(p)<=3): continue
            ys.add(tuple(sorted(sum(b) for b in p)))
        for y in ys:
            R=reals(W,y)
            # reduced: every realization class has >=2 elements ; sum-free: no group sum is a block value
            if any(len(c)<2 for r in R for c in r): continue
            M=set(g for r in R for c in r for m in range(2,len(c)+1) for g in itertools.combinations(c,m))
            if any(sum(g) in W for g in M): continue
            r=n-len(y); cnt[r]+=1
            if len(R)>1: multi[r]+=1
            # cheap key to avoid recomputing canonical forms: relabel values by pattern is not safe, so compute directly
            c=canon(W,y,R)
            classes[r].setdefault(c,(W,y,len(R)))
for r in (1,2,3):
    print("rank",r,"intervals",cnt[r],"multi-realization",multi[r],"isomorphism classes",len(classes[r]))
rho=Counter(v[2] for v in classes[3].values()); print("rank 3 classes by realization count of representative:",dict(rho))
for c,v in sorted(classes[3].items(), key=lambda kv:(kv[1][2],kv[0][1])): print("  atoms",c[1],"coatoms",len(c[2]),"deg",sorted(len(s) for s in c[2]),"rep",v)
