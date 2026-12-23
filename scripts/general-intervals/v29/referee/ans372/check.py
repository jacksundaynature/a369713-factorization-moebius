"""Independent finite referee checks, using only the Python standard library."""
import itertools as it
import json
import time
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

def canon(xs):
    return tuple(sorted(xs))

@lru_cache(None)
def subwords(w):
    c = Counter(w)
    return tuple(canon(x for x, n in zip(c, ns) for _ in range(n))
                 for ns in it.product(*(range(n+1) for n in c.values())))

def sub(a, b):
    assert not Counter(b)-Counter(a)
    return canon((Counter(a)-Counter(b)).elements())

def inside(a, b):
    return not Counter(a)-Counter(b)

def overlap(a, b):
    return sum((Counter(a)&Counter(b)).values()) >= 2

@lru_cache(None)
def partitions(w):
    # Partition labeled positions, then forget labels and singleton blocks.
    blocks = []
    out = set()
    def rec(i):
        if i == len(w):
            out.add(canon(canon(b) for b in blocks if len(b)>1))
            return
        for j in range(len(blocks)):
            blocks[j].append(w[i]); rec(i+1); blocks[j].pop()
        blocks.append([w[i]]); rec(i+1); blocks.pop()
    rec(0)
    return frozenset(out)

@lru_cache(None)
def below(f, h):
    # Exhaust every assignment of groups of f to capacity bins h.
    if sum(map(len, f)) > sum(map(len, h)):
        return False
    if not f:
        return True
    g = max(f, key=len)
    rest = list(f); rest.remove(g); rest = canon(rest)
    for b in set(h):
        if inside(g, b):
            bins = list(h); bins.remove(b)
            residual = sub(b, g)
            if len(residual)>1:
                bins.append(residual)
            if below(rest, canon(bins)):
                return True
    return False

def content(f):
    return canon(x for g in f for x in g)

def signature(f):
    return content(f), canon(map(sum, f))

class Model:
    def __init__(self, W, y):
        self.W, self.y = canon(W), canon(y)
        assert sum(W)==sum(y) and not set(W)&set(y)
        @lru_cache(None)
        def realize(w, targets):
            if not targets:
                return ((),) if not w else ()
            z = targets[0]
            return tuple(set(canon((g,)+r) for g in subwords(w)
                             if len(g)>1 and sum(g)==z
                             for r in realize(sub(w,g), targets[1:])))
        self.R = frozenset(realize(self.W,self.y))
        self.D = frozenset(canon(g for q in qs for g in q)
                           for r in self.R
                           for qs in it.product(*(partitions(c) for c in r)))
        self.M = frozenset(g for f in self.D for g in f)
        assert self.R and not any(sum(g) in W for g in self.M)
        self.sig = {f:signature(f) for f in self.D}
        self.N = sorted(self.D, key=lambda f:(sum(len(g)-1 for g in f),f))
        self.order = {(f,h):below(f,h) for f in self.N for h in self.N}
        self.lower = {f:{g for g in self.D if self.order[g,f]} for f in self.D}
        self.upper = {f:{g for g in self.D if self.order[f,g]} for f in self.D}
        self.eq = {f:{g for g in self.D if self.sig[f]==self.sig[g]} for f in self.D}

def maps(A,B):
    # Individualization and refinement on the full order and equivalence relations.
    if len(A.D)!=len(B.D):
        return []
    found=[]
    def rec(ca,cb):
        while True:
            def refine(P,c):
                return {f:(c[f], tuple(sorted(Counter(c[g] for g in P.lower[f]).items())),
                           tuple(sorted(Counter(c[g] for g in P.upper[f]).items())),
                           tuple(sorted(Counter(c[g] for g in P.eq[f]).items()))) for f in P.D}
            da,db=refine(A,ca),refine(B,cb)
            if Counter(da.values())!=Counter(db.values()):
                return
            codes={x:i for i,x in enumerate(sorted(set(da.values())))}
            na={f:codes[x] for f,x in da.items()}; nb={f:codes[x] for f,x in db.items()}
            stable=len(codes)==len(set(ca.values()))
            ca,cb=na,nb
            if stable:
                break
        groups=defaultdict(list)
        for f,c in ca.items():
            groups[c].append(f)
        choices=[c for c,fs in groups.items() if len(fs)>1]
        if not choices:
            inv={c:f for f,c in cb.items()}; a={f:inv[c] for f,c in ca.items()}
            assert all(A.order[f,g]==B.order[a[f],a[g]] and
                       (A.sig[f]==A.sig[g])==(B.sig[a[f]]==B.sig[a[g]])
                       for f in A.D for g in A.D)
            found.append(a); return
        c=min(choices,key=lambda c:len(groups[c])); f=min(groups[c]); tag=max(ca.values())+1
        for h in sorted(g for g in B.D if cb[g]==c):
            aa,bb=ca.copy(),cb.copy(); aa[f]=bb[h]=tag; rec(aa,bb)
    rec({f:int(f in A.R) for f in A.D},{f:int(f in B.R) for f in B.D})
    return found

def shape(g):
    return {(1,2):'T2',(3,):'T3a',(1,3):'T3b',(4,):'T4a'}.get(tuple(sorted(Counter(g).values())))

def expansion(g):
    u=Counter(g).most_common(1)[0][0]
    s=shape(g)
    if s=='T3a': return ((u,u),(u,u))
    if s=='T4a': return ((u,u),(u,u,u))
    v=next(v for v in g if v!=u)
    return canon(((u,u),canon((u,v) if s=='T2' else (u,u,v))))

def expand(f,X):
    return canon(q for g in f for q in (expansion(g) if g in X else (g,)))

def admissible(P,X):
    for g in X:
        u=Counter(g).most_common(1)[0][0]
        if expansion(g) in P.D:
            return False
        if shape(g)=='T3b' and (u,u,u) not in X:
            return False
        for R in P.R:
            for C in R:
                if inside(g,C) and not (C in X and (g==C or (g==(u,u,u) and shape(C)=='T3b'))):
                    return False
            if g in R:
                others=list(R); others.remove(g)
                if any(C.count(u)>1 or (shape(g)=='T2' and overlap(g,C)) for C in others):
                    return False
    return True

def subsets(xs):
    return (frozenset(q) for k in range(len(xs)+1) for q in it.combinations(xs,k))

class System:
    def __init__(self,P,X):
        self.X=X; self.e={f:expand(f,X) for f in P.D}
        assert len(set(self.e.values()))==len(P.D)
        self.D=frozenset(self.e.values()); self.R=frozenset(self.e[r] for r in P.R)
        self.M=frozenset(g for f in self.D for g in f)
        self.sig={self.e[f]:P.sig[f] for f in P.D}
        self.units=sorted(U for U in {canon(c) for r in self.R for k in range(1,len(r)+1)
                                       for c in it.combinations(r,k)} if self.unit(U))
    def restrict(self,f,U):
        return canon(g for g in f if any(inside(g,E) for E in U))
    def unit(self,U):
        for r in self.R:
            if inside(U,r):
                if any(overlap(c,E) for c in sub(r,U) for E in U): return False
            elif any(overlap(c,E) for c in r for E in U): return False
        rs=defaultdict(set)
        for f in self.D-self.R:
            rs[self.sig[f]].add(self.restrict(f,U))
        return all(len(vals)==1 or vals<={(),U} for vals in rs.values())

def necessary_unit_obstruction(S,T,b):
    inv={h:f for f,h in b.items()}
    needed=[(g,) for g in S.M if len(b[(g,)])!=1]
    needed += [inv[(g,)] for g in T.M if len(inv[(g,)])!=1]
    for f in needed:
        if not any(all(any(inside(g,E) for E in U) for g in f) for U in S.units):
            return f
    return None

def nstar(A,B,a):
    inv={h:f for f,h in a.items()}
    X=frozenset(g for g in A.M if len(a[(g,)])!=1)
    Y=frozenset(g for g in B.M if len(inv[(g,)])!=1)
    if not all(shape(g) for g in X|Y) or not admissible(A,X) or not admissible(B,Y): return None
    ea={f:expand(f,X) for f in A.D}; eb={f:expand(f,Y) for f in B.D}
    b={ea[f]:eb[a[f]] for f in A.D}
    psi={g:b[(g,)][0] for g in A.M-X if len(b[(g,)])==1}
    if set(psi)!=A.M-X or set(psi.values())!=B.M-Y or len(set(psi.values()))!=len(psi): return None
    if not all(canon(psi[g] for g in k)==b[k] for k in b): return None
    # Full packing condition (a), with multiplicities, via all families below each group.
    for g in psi:
        lhs={canon(psi[q] for q in f) for f in partitions(g) if all(q in psi for q in f)}
        rhs={f for f in partitions(psi[g]) if all(q in B.M-Y for q in f)}
        if lhs!=rhs: return None
    assert {canon(psi[g] for g in ea[r]) for r in A.R}=={eb[r] for r in B.R}
    Q=not {psi[p] for g in X for p in expansion(g)} & {p for g in Y for p in expansion(g)}
    return X,Y,psi,Q

def flip(f,u,v):
    a=canon((u,u,v)); p=(u,u); q=canon((u,v))
    c=Counter(f)
    if c[a]: c[a]-=1; c[p]+=1; c[q]+=1
    elif c[p] and c[q]: c[p]-=1; c[q]-=1; c[a]+=1
    return canon(c.elements())

def flipcheck(P,u,v):
    G=canon((u,u,u,v)); q=canon((u,v))
    t1=all(C==G for R in P.R for C in R if inside(q,C))
    t2=all(sum(C.count(u)>=2 for C in R)==1 for R in P.R if G in R)
    assert t1 and t2
    a={f:flip(f,u,v) for f in P.D}
    assert set(a.values())==set(P.D) and all(a[a[f]]==f for f in P.D)
    assert all(a[r]==r for r in P.R)
    assert all(P.order[f,h]==P.order[a[f],a[h]] for f in P.D for h in P.D)
    witnesses=[(f,h,a[f],a[h]) for f in P.D-P.R for h in P.D-P.R
               if P.sig[f]==P.sig[h] and P.sig[a[f]]!=P.sig[a[h]]]
    return a, {'realizations':len(P.R),'families':len(P.D),'T3':not witnesses,
               'equivalence_failure':witnesses[:1]}

PA=[((30,30,34,34,34,34,34,51,51,51,72,180),(64,102,102,153,214),(6,6,6,10,10,10,15,15,15,24,60),(30,30,45,72)),
    ((30,48,48,72,73,73,73,108,111,111,111,114),(96,102,219,222,333),(16,20,20,20,21,44,44,44,72,72,72),(60,88,132,165)),
    ((24,24,24,29,29,29,29,43,43,43,57),(72,86,87,129),(43,43,43,43,43,48,48,48,81,81,81,114),(91,91,129,162,243)),
    ((5,5,5,5,8,8,8,12,12,12,19),(15,24,24,36),(48,48,74,74,74,108,111,111,111,111,111,114),(159,159,222,222,333))]

def census():
    out=[]
    for i,(W,y,V,z) in enumerate(PA):
        A,B=Model(W,y),Model(V,z)
        SA=[System(A,X) for X in subsets(sorted(g for g in A.M if shape(g))) if admissible(A,X)]
        SB=[System(B,Y) for Y in subsets(sorted(g for g in B.M if shape(g))) if admissible(B,Y)]
        iso=maps(A,B); bad=[a for a in iso if nstar(A,B,a) is None]
        obstruction_count=0
        for a in bad:
            for S in SA:
                for T in SB:
                    b={S.e[f]:T.e[a[f]] for f in A.D}
                    assert necessary_unit_obstruction(S,T,b) is not None
                    obstruction_count+=1
        auto_data=[]
        for P in (A,B):
            autos=maps(P,P); good=[a for a in autos if nstar(P,P,a) is not None]
            flips=[]
            for G in {g for r in P.R for g in r if shape(g)=='T3b'}:
                u=Counter(G).most_common(1)[0][0]; v=next(v for v in G if v!=u)
                if not all(C==G for r in P.R for C in r if inside(canon((u,v)),C)): continue
                if not all(sum(C.count(u)>=2 for C in r)==1 for r in P.R if G in r): continue
                t,info=flipcheck(P,u,v)
                if info['T3']: flips.append(t)
            assert len(flips)==1
            t=flips[0]
            assert all(nstar(P,P,{f:a[t[f]] for f in P.D}) is not None for a in autos if a not in good)
            auto_data.append({'automorphisms':len(autos),'Nstar':len(good),'flips':len(flips)})
        row={'pair':i+2,'families':[len(A.D),len(B.D)],'realizations':[len(A.R),len(B.R)],
             'shaped_groups':[sum(bool(shape(g)) for g in A.M),sum(bool(shape(g)) for g in B.M)],
             'admissible_sets':[len(SA),len(SB)],'isomorphisms':len(iso),'non_Nstar':len(bad),
             'necessary_unit_obstructions':obstruction_count,'automorphisms':auto_data}
        out.append(row); print(json.dumps(row),flush=True)
    return out

def examples():
    P=Model((2,2,2,3,3,3,3,3),(6,6,9)); a,r=flipcheck(P,2,3)
    assert r['T3']
    S=System(P,frozenset())
    r['no_original_unit_for_uuv']=not any(any(inside((2,2,3),E) for E in U) for U in S.units)
    out={'N3':r}
    P=Model((7,7,7,7,15,15,16),(37,37)); _,r=flipcheck(P,7,16)
    assert not r['T3']; out['T3_failure']=r
    # A two-sided Q example in which both rewritten expansion pairs are repeated.
    A=Model((2,2,2,101,101,101,101,103,107),(6,202,202,210))
    B=Model((5,5,5,5,7,7,201,201,201),(10,10,14,603))
    # Construct a product map explicitly from the expansion coordinates.
    X=frozenset({(2,2,2)}); Y=frozenset({(201,201,201)})
    ps={(2,2):(5,5),(101,101):(201,201),(103,107):(7,7)}
    eb={expand(f,Y):f for f in B.D}
    a={f:eb[canon(ps[g] for g in expand(f,X))] for f in A.D}
    assert any(a==b for b in maps(A,B))
    d=nstar(A,B,a); assert d is not None and d[3] and d[0] and d[1]
    cert=[]
    for P,Q,X,Y,psi in ((A,B,d[0],d[1],d[2]),(B,A,d[1],d[0],{v:k for k,v in d[2].items()})):
        Sp,Sq=System(P,frozenset()),System(Q,frozenset())
        units=[]
        for g in X:
            U=(g,); V=canon(psi[p] for p in expansion(g))
            assert U in Sp.units and V in Sq.units
            assert all(not overlap(g,C) or C==g for R in P.R for C in R)
            units.append([U,V])
        cert.append(units)
    out['N4_repeated_pairs']={'families':[len(A.D),len(B.D)],'units_both_directions':cert}
    # A nontrivial census Q case, including several realizations.
    A=Model((16,16,16,19,19,19,19,20,20,20,21,21),(32,37,40,57,60))
    B=Model((10,10,16,16,16,27,27,27,36,36,38,38),(52,52,54,58,81))
    accepted=[]
    for a in maps(A,B):
        d=nstar(A,B,a)
        if d is None or not d[3] or not d[0] or not d[1]: continue
        X,Y,ps,_=d; Sp,Sq=System(A,frozenset()),System(B,frozenset())
        cert=[]
        for g in X:
            U=(g,); V=canon(ps[p] for p in expansion(g)); assert U in Sp.units and V in Sq.units
            cert.append([U,V])
        ip={v:k for k,v in ps.items()}
        for h in Y:
            U=canon(ip[p] for p in expansion(h)); V=(h,); assert U in Sp.units and V in Sq.units
            cert.append([U,V])
        # Verify the entire B' formula, with each local map restricted from a.
        for f in A.D:
            parts=[Sp.restrict(f,U) for U,V in cert]
            ker=sub(f,canon(g for p in parts for g in p))
            image=canon(g for p in parts for g in a[p])+canon(ps[g] for g in ker)
            assert canon(image)==a[f]
        accepted.append(cert)
    assert accepted
    out['N4_census_Q']={'families':[len(A.D),len(B.D)],'realizations':[len(A.R),len(B.R)],
                         'Q_maps':len(accepted),'certificates':accepted}
    return out

if __name__=='__main__':
    import sys
    start=time.monotonic()
    mode=sys.argv[1]
    data=census() if mode=='census' else examples()
    Path(mode+'_results.json').write_text(json.dumps(data,indent=2)+'\n')
    print(mode,'PASS',round(time.monotonic()-start,3),flush=True)
