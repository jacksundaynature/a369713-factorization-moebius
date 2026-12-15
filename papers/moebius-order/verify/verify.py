#!/usr/bin/env python3
"""Exact, standard-library checks for the paper. Written anew for this package."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from fractions import Fraction
from pathlib import Path
import json, math, time, sys
popcount = int.bit_count if hasattr(int, "bit_count") else lambda n: bin(n).count("1")
ROOT = Path(__file__).resolve().parents[1]

def bits(n):
    while n:
        t = n & -n
        yield t.bit_length()-1
        n -= t

def merges(p):
    """Every distinct binary merge of a sorted tuple of positive integers."""
    ans = set()
    for i in range(len(p)):
        if i and p[i] == p[i-1]:
            continue
        for j in range(i+1, len(p)):
            if j > i+1 and p[j] == p[j-1]:
                continue
            ans.add(tuple(sorted(p[:i]+p[i+1:j]+p[j+1:]+(p[i]+p[j],))))
    return ans

def down_from_top(v, allowed):
    """All refinements using allowed scalar block values (only for shallow ranks)."""
    out=set()
    for i,t in enumerate(v):
        if i and t==v[i-1]: continue
        for a in allowed:
            if a>t//2: break
            if t-a in allowed:
                out.add(tuple(sorted(v[:i]+v[i+1:]+(a,t-a))))
    return out

def full_poset(bottom, compute_up=True):
    seen={tuple(sorted(bottom))}; layer=seen.copy()
    while layer:
        new=set()
        for p in layer: new.update(merges(p))
        new -= seen; seen.update(new); layer=new
    elements=sorted(seen,key=lambda p:(-len(p),p))
    return poset_data(elements, compute_up)

def poset_data(elements, compute_up=True):
    """A merge-convex list, ordered from finer to coarser."""
    index={p:i for i,p in enumerate(elements)}
    covers=[[index[q] for q in merges(p) if q in index] for p in elements]
    if not compute_up: return elements,covers,None
    up=[0]*len(elements)
    for i in range(len(elements)-1,-1,-1):
        a=1<<i
        for j in covers[i]: a |= up[j]
        up[i]=a
    return elements,covers,up

def vector_bottom(shape):
    radix=max(shape,default=0)+1
    return tuple(sorted(radix**i for i,m in enumerate(shape) for _ in range(m)))

def encode(blocks,shape):
    radix=max(shape,default=0)+1
    return tuple(sorted(sum(x*radix**i for i,x in enumerate(v)) for v in blocks))

def interval_data(u,v):
    """Enumerate at most the rank-depth of merges, then retain predecessors of v."""
    u=tuple(sorted(u));v=tuple(sorted(v));seen={u};layer={u}
    for _ in range(len(u)-len(v)):
        layer={q for p in layer for q in merges(p)}
        seen.update(layer)
    els,cov,up=poset_data(sorted(seen,key=lambda p:(-len(p),p)))
    t=els.index(v)
    return poset_data([p for i,p in enumerate(els) if up[i]>>t&1])

def mobius_column(data,top=None,predecessors=None):
    els,_,up=data;n=len(els)
    if top is None: top=n-1
    # Group equal already computed values into bitsets. Counting intersections
    # evaluates the defining sum exactly, without materializing a dense matrix.
    groups={};values={top:1};groups[1]=1<<top;seen=1<<top
    for i in (range(top-1,-1,-1) if predecessors is None else reversed(predecessors)):
        if i==top or not (up[i]>>top&1): continue
        mask=up[i]&seen
        if popcount(mask)<len(groups):
            val=-sum(values[k] for k in bits(mask))
        else:
            val=-sum(c*popcount(up[i]&mask) for c,mask in groups.items())
        values[i]=val
        if val:
            groups[val]=groups.get(val,0)|(1<<i)
            seen |= 1<<i
    return values

def all_signs(data,coordinate_perms=None,shape=None,verify_values=False):
    els,cov,_=data
    down=[1<<i for i in range(len(els))]
    for i,cs in enumerate(cov):
        for j in cs: down[j] |= down[i]
    count=sum(popcount(m)-1 for m in down)
    markers=None;marked_covers={};canonicalizers=None;units=set()
    if shape is not None:
        radix=max(shape)+1;powers=[radix**i for i in range(len(shape))];units=set(powers)
        markers=[]
        for p in els:
            row=[]
            for power in powers:
                carriers=[x for x in p if x//power%radix]
                row.append(carriers[0] if len(carriers)==1 else None)
            markers.append(row)
        canonicalizers=[]
        for perm in permutations(range(len(shape))):
            @lru_cache(None)
            def transform(x,perm=perm):
                return sum((x//powers[perm[i]]%radix)*powers[i] for i in range(len(shape)))
            canonicalizers.append(transform)
    def marked_value(x,j,ix,values):
        if markers is None:return None
        for c,w in enumerate(markers[x]):
            if w is not None and w!=markers[j][c]:
                key=(x,w)
                if key not in marked_covers:marked_covers[key]=[z for z in cov[x] if w not in els[z]]
                return -sum(values[ix[z]] for z in marked_covers[key] if z in ix)
        return None
    checked=0;bad=0;columns=0;seen_columns=set();marked_steps=0
    for j,v in enumerate(els):
        if canonicalizers:
            residual=tuple(x for x in v if x not in units)
            key=min(tuple(sorted(f(x) for x in residual)) for f in canonicalizers)
            if key in seen_columns:continue
            seen_columns.add(key)
        elif coordinate_perms and any(f(v)<v for f in coordinate_perms):continue
        ids=list(reversed(list(bits(down[j]))));ix={x:i for i,x in enumerate(ids)};size=len(ids)
        # Coarsest first: every upper set fits below the current bit index.
        local_up=[0]*size
        for i,x in enumerate(ids):
            mask=1<<i
            for z in cov[x]:
                k=ix.get(z)
                if k is not None:mask |= local_up[k]
            local_up[i]=mask
        values=[0]*size;values[0]=1;seen=1;groups={1:1}
        positive_planes=[1];negative_planes=[]
        reference=mobius_column(data,j) if verify_values else None
        for i in range(1,size):
            c=marked_value(ids[i],j,ix,values)
            if c is not None:marked_steps+=1
            else:
                mask=local_up[i]&seen
                cost=min(len(groups),len(positive_planes)+len(negative_planes))
                if popcount(mask)<cost:c=-sum(values[k] for k in bits(mask))
                elif len(groups)<=len(positive_planes)+len(negative_planes):
                    c=-sum(value*popcount(local_up[i]&mask) for value,mask in groups.items())
                else:
                    c=-sum(popcount(mask&plane)<<bit for bit,plane in enumerate(positive_planes))
                    c+=sum(popcount(mask&plane)<<bit for bit,plane in enumerate(negative_planes))
            if reference is not None:assert c==reference[ids[i]],(j,ids[i],c,reference[ids[i]])
            values[i]=c
            if c:
                groups[c]=groups.get(c,0)|(1<<i);seen |= 1<<i
                planes=positive_planes if c>0 else negative_planes
                magnitude=abs(c)
                while len(planes)<magnitude.bit_length():planes.append(0)
                for bit in bits(magnitude):planes[bit] |= 1<<i
            if c*(-1)**(len(els[ids[i]])-len(v))<0:bad+=1
        columns+=1;checked+=size-1
    return dict(elements=len(els),intervals=count,columns=columns,computed_pairs=checked,bad=bad,marked_steps=marked_steps)

def scalar_checks():
    data=full_poset((1,)*19)
    ans=all_signs(data)
    assert ans['elements']==490 and ans['intervals']==58459 and ans['bad']==0,ans
    for n in range(1,22):
        d=full_poset((1,)*n); vals=mobius_column(d)
        assert all(c*(-1)**(len(d[0][i])-1)>=0 for i,c in vals.items()),n
    return {'A19':ans,'C_range':[1,21]}

def shape_permutations(shape):
    radix=max(shape)+1
    powers=[radix**i for i in range(len(shape))]
    valid=[p for p in permutations(range(len(shape))) if tuple(shape[i] for i in p)==shape and p!=tuple(range(len(shape)))]
    functions=[]
    for p in valid:
        @lru_cache(None)
        def transform_block(x,p=p):
            digits=[x//b%radix for b in powers]
            return sum(digits[p[i]]*powers[i] for i in range(len(shape)))
        def transform(v,f=transform_block): return tuple(sorted(map(f,v)))
        functions.append(transform)
    return functions

# Rank-three certificate validation uses rational linear algebra, not a
# bounded search for integer weights. The data supply representatives only.
def rref(rows,dim):
    a=[list(map(Fraction,r)) for r in rows if any(r)]
    rank=0
    for col in range(dim):
        pivot=next((i for i in range(rank,len(a)) if a[i][col]),None)
        if pivot is None: continue
        a[rank],a[pivot]=a[pivot],a[rank]
        t=a[rank][col];a[rank]=[x/t for x in a[rank]]
        for i in range(len(a)):
            if i!=rank and a[i][col]:
                t=a[i][col];a[i]=[x-t*y for x,y in zip(a[i],a[rank])]
        rank+=1
    return tuple(tuple(r) for r in a[:rank])

def normalized_row(row):
    den=math.lcm(*(x.denominator if isinstance(x,Fraction) else 1 for x in row))
    v=[int(x*den) for x in row]
    g=math.gcd(*v)
    if not g: return tuple(v)
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v)

def positive_kernel(eq,dim):
    """Eg=0,g>0 iff E h=-E 1 has a nonnegative basic solution."""
    rank=len(eq)
    if not rank:return True
    rhs=[-sum(row) for row in eq]
    for cols in combinations(range(dim),rank):
        a=[tuple(row[j] for j in cols)+(rhs[i],) for i,row in enumerate(eq)]
        rr=rref(a,rank)
        if len(rr)!=rank:continue
        if any(rr[i][i]!=1 for i in range(rank)):continue
        if all(row[-1]>=0 for row in rr):return True
    return False

def compositions(n):
    if n==0:yield ();return
    for i in range(1,n+1):
        for tail in compositions(n-i):yield (i,)+tail

def comparisons(k,groups):
    """Relevant subset-sum equations, expressed in positive distinct-value gaps.

    For four and five leaves every difference of two subsets of sizes one to
    three is used; for five leaves this includes the complementary
    pair/triple rows (two equal active targets).  For six leaves only
    pair/pair rows are used (Section 5.1 explains why)."""
    sizes=(1,2,3) if k<6 else (2,)
    subsets=[c for n in sizes for c in combinations(range(k),n)]
    d=1+max(groups);result=set()
    for a,b in combinations(subsets,2):
        row=[0]*d
        for sign,indices in ((1,a),(-1,b)):
            for i in indices:
                for j in range(groups[i]+1):row[j]+=sign
        row=normalized_row(row)
        if min(row)<0<max(row):result.add(row)
    return sorted(result)

def check_patterns(k):
    records=json.loads((ROOT/'certificates'/('patterns%d.json'%k)).read_text())
    bygroups=defaultdict(dict)
    for seeds in records:
        assert len(seeds)==k and seeds==sorted(seeds) and min(seeds)>0
        distinct=sorted(set(seeds));groups=tuple(distinct.index(x) for x in seeds)
        gaps=[distinct[0]]+[b-a for a,b in zip(distinct,distinct[1:])]
        comp=comparisons(k,groups)
        eq=rref([r for r in comp if sum(x*y for x,y in zip(r,gaps))==0],len(gaps))
        assert eq not in bygroups[groups]
        bygroups[groups][eq]=seeds
    edges=0
    for mult in compositions(k):
        groups=tuple(i for i,m in enumerate(mult) for _ in range(m))
        assert groups in bygroups
        flats=bygroups[groups];dim=len(mult);comp=comparisons(k,groups)
        assert () in flats
        for eq in flats:
            for h in comp:
                child=rref(eq+(h,),dim)
                if child==eq:continue
                edges+=1
                assert child in flats or not positive_kernel(child,dim),(k,groups,eq,h)
    assert len(records)=={4:36,5:659,6:296}[k]
    return records,edges

@lru_cache(maxsize=30000)
def canonical_graph(rows,b):
    """Exact rank-preserving canonical labeling by equitable refinement."""
    a=len(rows);n=a+b
    adj=list(rows)
    adj=[r<<a for r in rows]+[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(b)]
    def refine(cells):
        while True:
            masks=[sum(1<<v for v in c) for c in cells]
            new=[]
            for cell in cells:
                buckets=defaultdict(list)
                for v in cell:buckets[tuple(popcount(adj[v]&m) for m in masks)].append(v)
                new.extend(tuple(buckets[key]) for key in sorted(buckets))
            new=tuple(new)
            if new==cells:return cells
            cells=new
    def visit(cells):
        cells=refine(cells)
        choices=[(len(c),i) for i,c in enumerate(cells) if len(c)>1]
        if not choices:
            order=[c[0] for c in cells];left=[v for v in order if v<a];right=[v for v in order if v>=a]
            return tuple(sum(1<<j for j,w in enumerate(right) if adj[v]>>w&1) for v in left)
        _,i=min(choices);cell=cells[i];seen=set();best=None
        for v in cell:
            # Vertices with identical full neighbourhoods are interchangeable.
            if adj[v] in seen:continue
            seen.add(adj[v])
            rest=tuple(w for w in cell if w!=v)
            value=visit(cells[:i]+((v,),rest)+cells[i+1:])
            if best is None or value<best:best=value
        return best
    return (a,b,visit((tuple(range(a)),tuple(range(a,n)))))

def rank3_graph(u,v):
    """Construct actual interval graph using two merges and one inverse merge."""
    u=tuple(sorted(u));v=tuple(sorted(v))
    assert len(u)-len(v)==3 and sum(u)==sum(v)
    candidates=set()
    for j,t in enumerate(v):
        if j and t==v[j-1]:continue
        for x in range(1,t//2+1):
            candidates.add(tuple(sorted(v[:j]+v[j+1:]+(x,t-x))))
    adjacency={p:merges(p)&candidates for p in merges(u)}
    adjacency={p:s for p,s in adjacency.items() if s}
    coatoms=sorted(set().union(*adjacency.values()))
    ix={p:i for i,p in enumerate(coatoms)}
    rows=tuple(sorted(sum(1<<ix[q] for q in s) for p,s in sorted(adjacency.items())))
    return rows,len(coatoms)

def spectator_options(seeds,k):
    if k==6:yield ();return
    caps=Counter()
    if k==4:
        for r in (2,3):
            for ids in combinations(range(k),r):caps[sum(seeds[i] for i in ids)]=1
        for pair in combinations(range(k),2):
            s=sum(seeds[i] for i in pair)
            if 2*s==sum(seeds):caps[s]=2
    else:
        for pair in combinations(range(k),2):caps[sum(seeds[i] for i in pair)]=1
    keys=sorted(caps)
    for counts in product(*(range(caps[t]+1) for t in keys)):
        yield tuple(t for t,c in zip(keys,counts) for _ in range(c))

def rank3_census():
    allkeys=set();counts={};configs=0;closure_checks={}
    for k in (4,5,6):
        records,edges=check_patterns(k);closure_checks[k]=edges;keys=set()
        for seeds0 in records:
            seeds=tuple(seeds0)
            if k==6:
                # Pair-only signatures can be translated away from all
                # singleton-pair collisions without changing any relevant data.
                seeds=tuple(x+max(seeds)+1 for x in seeds)
            total=sum(seeds)
            if k==4:targets={(total,)}
            elif k==5:
                targets={tuple(sorted((sum(seeds[i] for i in pair),total-sum(seeds[i] for i in pair)))) for pair in combinations(range(k),2)}
            else:
                def pairings(ids):
                    if not ids:yield ();return
                    i=ids[0]
                    for j in ids[1:]:
                        for tail in pairings(tuple(x for x in ids if x not in (i,j))):yield (seeds[i]+seeds[j],)+tail
                targets={tuple(sorted(t)) for t in pairings(tuple(range(6)))}
            targets={t for t in targets if not set(t)&set(seeds)}
            for t in targets:
                if k==5:
                    # Only pairs from complementary triples of admissible active
                    # pair/triple groupings can be disturbed spectators.
                    eligible=set()
                    for pair in combinations(range(5),2):
                        s=sum(seeds[i] for i in pair)
                        if tuple(sorted((s,total-s)))!=t:continue
                        rest=[i for i in range(5) if i not in pair]
                        eligible.update(sum(seeds[i] for i in p) for p in combinations(rest,2))
                    opts=(tuple(x for j,x in enumerate(sorted(eligible)) if mask>>j&1) for mask in range(1<<len(eligible)))
                else:opts=spectator_options(seeds,k)
                for spectators in opts:
                    rows,b=rank3_graph(seeds+spectators,t+spectators)
                    keys.add(canonical_graph(rows,b));configs+=1
        counts[k]=len(keys);allkeys.update(keys)
    assert counts=={4:1270,5:160,6:4},counts
    assert len(allkeys)==1421,len(allkeys)
    catalogue=json.loads((ROOT/'certificates/rank3_catalog.json').read_text())
    certkeys=set();freq=Counter();disconnected=0
    for item in catalogue:
        rows,b=rank3_graph(item['lower'],item['upper'])
        key=canonical_graph(rows,b)
        assert key==canonical_graph(tuple(sorted(item['rows'])),item['coatoms'])
        assert key not in certkeys;certkeys.add(key)
        a=len(rows);e=sum(popcount(r) for r in rows);mu=a+b-e-1
        assert (a,e,mu)==(item['atoms'],item['edges'],item['moebius'])
        freq[mu]+=1
        adj=[r<<a for r in rows]+[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(b)]
        unseen=(1<<(a+b))-1;components=[]
        while unseen:
            seen=unseen&-unseen;front=seen
            while front:
                nxt=0
                for i in bits(front):nxt|=adj[i]
                front=nxt&~seen;seen|=front
            components.append(popcount(seen));unseen&=~seen
        if len(components)>1:
            disconnected+=1
            assert sorted(components)==[6,6] and all(popcount(x)==2 for x in adj)
    assert allkeys==certkeys and disconnected==1
    assert set(freq)==set(range(-41,1))
    assert max(x['atoms'] for x in catalogue)==25
    assert max(x['coatoms'] for x in catalogue)==25
    assert max(sum(x['lower']) for x in catalogue)==168
    assert max(len(x['lower']) for x in catalogue)==14
    return dict(types=len(allkeys),profiles=counts,configurations=configs,closure_tests=closure_checks,mu_frequencies=dict(sorted(freq.items())),disconnected_types=disconnected)

# ---------------------------------------------------------------------------
# Supplementary rank-three checks added in revision.  They test, on bounded
# ranges, the three steps of Section 5.1 that the census above takes from the
# paper: (i) Lemma 5.2's spectator candidates and caps, (ii) the transfer of an
# interval to the certificate representative of its equality signature, and
# (iii) the translation used for profile (2,2,2).  They also enumerate rank-
# three intervals of small posets directly, without any reduction.  Passing
# them is evidence on the stated ranges, not a proof of the general steps.
def leaf_partitions(k):
    """Active target groupings as tuples of leaf-index blocks."""
    if k==4:return [((0,1,2,3),)]
    if k==5:return [(tuple(i for i in range(5) if i not in p),p) for p in combinations(range(5),2)]
    def matchings(ids):
        if not ids:yield ();return
        i=ids[0]
        for j in ids[1:]:
            for tail in matchings(tuple(x for x in ids if x not in (i,j))):yield ((i,j),)+tail
    return list(matchings(tuple(range(6))))

@lru_cache(maxsize=None)
def laminar_families(block):
    """All laminar families of subsets of block of size 2..len(block)-1."""
    cands=[c for n in range(2,len(block)) for c in combinations(block,n)]
    fams=[()]
    def ok(a,b):
        sa,sb=set(a),set(b);return sa<=sb or sb<=sa or not (sa&sb)
    for c in cands:
        fams+= [f+(c,) for f in fams if all(ok(c,x) for x in f)]
    return fams

def forest_caps(seeds,t):
    """M_w of Lemma 5.2 by direct enumeration of all normalized forests."""
    k=len(seeds);caps=Counter()
    for part in leaf_partitions(k):
        if tuple(sorted(sum(seeds[i] for i in b) for b in part))!=t:continue
        for fams in product(*(laminar_families(b) for b in part)):
            c=Counter(sum(seeds[i] for i in x) for f in fams for x in f)
            for w,m in c.items():caps[w]=max(caps[w],m)
    return caps

def census_caps(seeds,t):
    """The spectator candidates and caps that rank3_census enumerates."""
    k=len(seeds)
    if k==6:return Counter()
    if k==4:
        caps=Counter()
        for r in (2,3):
            for ids in combinations(range(k),r):caps[sum(seeds[i] for i in ids)]=1
        for pair in combinations(range(k),2):
            s=sum(seeds[i] for i in pair)
            if 2*s==sum(seeds):caps[s]=2
        return caps
    total=sum(seeds);caps=Counter()
    for pair in combinations(range(5),2):
        s=sum(seeds[i] for i in pair)
        if tuple(sorted((s,total-s)))!=t:continue
        rest=[i for i in range(5) if i not in pair]
        for q in combinations(rest,2):caps[sum(seeds[i] for i in q)]=1
    return caps

def signature(seeds):
    k=len(seeds);distinct=sorted(set(seeds));groups=tuple(distinct.index(x) for x in seeds)
    gaps=[distinct[0]]+[b-a for a,b in zip(distinct,distinct[1:])]
    return groups,rref([r for r in comparisons(k,groups) if sum(x*y for x,y in zip(r,gaps))==0],len(gaps))

def rank3_type(u,v):
    rows,b=rank3_graph(u,v);return canonical_graph(rows,b)

def rank3_reduction(full=False):
    catalogue=json.loads((ROOT/'certificates/rank3_catalog.json').read_text())
    known={rank3_type(x['lower'],x['upper']) for x in catalogue}
    reps={}
    for k in (4,5,6):
        for r in json.loads((ROOT/'certificates'/('patterns%d.json'%k)).read_text()):
            reps[signature(tuple(r))]=tuple(r)
    bound={4:9,5:7,6:6} if not full else {4:11,5:8,6:7}
    stats=Counter()
    for k in (4,5,6):
        def tuples(k,top,start=1):
            if k==0:yield ();return
            for x in range(start,top+1):
                for tail in tuples(k-1,top,x):yield (x,)+tail
        for seeds in tuples(k,bound[k]):
            rep=reps[signature(seeds)];stats['tuples_%d'%k]+=1
            if k==6:rep=tuple(x+max(rep)+1 for x in rep)
            seen=set()
            for part in leaf_partitions(k):
                t=tuple(sorted(sum(seeds[i] for i in b) for b in part))
                if set(t)&set(seeds) or t in seen:continue
                seen.add(t);tr=tuple(sorted(sum(rep[i] for i in b) for b in part))
                if k==5 and t[0]==t[1]:stats['equal_active_targets_5']+=1
                caps=forest_caps(seeds,t)
                # (i) the census enumerates exactly the forest caps.
                assert +caps==+census_caps(seeds,t),(seeds,t,caps)
                # A leaf subset realizing each spectator value, for transfer.
                where={}
                for n in range(2,k):
                    for ids in combinations(range(k),n):where.setdefault(sum(seeds[i] for i in ids),ids)
                keys=sorted(w for w in caps if caps[w])
                full_m=tuple(w for w in keys for _ in range(caps[w]))
                for counts in product(*(range(caps[w]+1) for w in keys)):
                    m=tuple(w for w,c in zip(keys,counts) for _ in range(c))
                    key=rank3_type(seeds+m,t+m);stats['configurations']+=1
                    assert key in known,(seeds,t,m)
                    # (ii) transfer to the certificate representative.
                    mr=tuple(sum(rep[i] for i in where[w]) for w in m)
                    assert rank3_type(rep+mr,tr+mr)==key,(seeds,t,m,rep)
                    if k==6:
                        # (iii) translation by any large constant.
                        for M in (max(seeds)+1,2*max(seeds)+3):
                            sh=tuple(x+M for x in seeds);ts=tuple(sorted(sum(sh[i] for i in b) for b in part))
                            assert rank3_type(sh,ts)==key,(seeds,t,M)
                        stats['translations']+=2
                # (i') spectator retention: one more occurrence of any value w
                # whose multiplicity already equals its cap leaves the type unchanged.
                total=sum(seeds)
                for m in ((),full_m):
                    base=rank3_type(seeds+m,t+m);have=Counter(m)
                    for w in range(1,total+2):
                        if have[w]<caps[w]:continue
                        assert rank3_type(seeds+m+(w,),t+m+(w,))==base,(seeds,t,m,w)
                        stats['retentions']+=1
    # (iv) direct enumeration of every rank-three interval of small posets.
    shapes=[(n,) for n in range(3,(21 if not full else 29))]+[(4,2),(3,3),(5,2),(4,3),(3,2,2),(2,2,2,1),(4,2,2),(3,3,2),(2,2,2,2)]
    if full:shapes+=[(5,5),(9,2),(5,2,2),(3,2,2,2),(6,4),(4,4,2)]
    direct=Counter();found=set()
    for shape in shapes:
        els=full_poset(vector_bottom(shape),False)[0]
        for u in els:
            l1=merges(u);l3=set()
            for p in l1:
                for q in merges(p):l3|=merges(q)
            for v in l3:
                key=rank3_type(u,v);assert key in known,(shape,u,v)
                found.add(key);direct['intervals']+=1
        direct['shapes']+=1
    stats.update({'direct_'+a:b for a,b in direct.items()})
    stats['direct_types']=len(found)
    return dict(sorted(stats.items()))

def sign_witnesses():
    result=[]
    for rec in json.loads((ROOT/'certificates/sign_witnesses.json').read_text()):
        shape=rec['shape'];u=encode(rec['lower'],shape);v=encode(rec['upper'],shape)
        assert tuple(map(sum,zip(*rec['lower'])))==tuple(shape)
        assert tuple(map(sum,zip(*rec['upper'])))==tuple(shape)
        data=interval_data(u,v);values=mobius_column(data)
        value=values[0];rank=len(u)-len(v)
        assert value==rec['mu'] and (-1)**rank*value<0,(rec['name'],value)
        if rec['name']=='A_5_4_4_2':
            ranks=Counter(len(u)-len(p) for p in data[0]);sums=Counter()
            # For the rankwise lower-row sums, invert from the bottom directly.
            row={0:1}
            for j in range(1,len(data[0])):
                row[j]=-sum(c for i,c in row.items() if data[2][i]>>j&1)
            for i,c in row.items():sums[len(u)-len(data[0][i])]+=c
            assert [ranks[i] for i in range(6)]==[1,6,13,13,6,1]
            assert [sums[i] for i in range(6)]==[1,-6,11,-7,0,1]
        result.append(dict(name=rec['name'],elements=len(data[0]),rank=rank,mu=value))
    return result

def scalar_negative():
    result=[]
    for rec in json.loads((ROOT/'certificates/scalar_negative.json').read_text()):
        u=tuple(i+1 for i,m in enumerate(rec['counts']) for _ in range(m))
        assert sum(u)==rec['n']
        data=full_poset(u);c=mobius_column(data)[0]
        assert c==rec['mu'] and c*(-1)**(len(u)-1)<0,(rec,c)
        result.append(dict(n=rec['n'],elements=len(data[0]),rank=len(u)-1,mu=c))
    return result

def positive_check(shape):
    rec=next(r for r in json.loads((ROOT/'certificates/sign_positive.json').read_text()) if tuple(r['shape'])==shape)
    data=full_poset(vector_bottom(shape),False);r=all_signs(data,shape=shape)
    assert r['elements']==rec['elements'] and r['intervals']==rec['intervals'] and r['bad']==0,r
    return r

def disconnected_checks():
    # Verify the finite seed exclusion used after the six-cycle normal form.
    tested={}
    for bounds in ((18,),(8,4),(4,4,4)):
        d=len(bounds);total=0
        for h in product(*(range(x//3+1) for x in bounds)):
            if not any(h):continue
            capacity=tuple((x-3*y)//2 for x,y in zip(bounds,h))
            seeds=list(product(*(range(x+1) for x in capacity)))
            for triple in combinations(seeds,3):
                if any(sum(b[j] for b in triple)>capacity[j] for j in range(d)):continue
                for side in product((0,1),repeat=sum(x>0 for x in h)):
                    it=iter(side);p=tuple(x*next(it) if x else 0 for x in h);q=tuple(x-y for x,y in zip(h,p))
                    sources=[tuple(b[j]+z[j] for j in range(d)) for b in triple for z in (p,q)]
                    if not all(any(x) for x in sources):continue
                    targets=[tuple(triple[i][j]+triple[k][j]+h[j] for j in range(d)) for i,k in combinations(range(3),2)]
                    total+=1
                    assert set(sources)&set(targets),(bounds,h,triple,p,q)
        tested[str(bounds)]=total
    witnesses=[
        ((19,),[[1],[2],[2],[3],[5],[6]],[[4],[7],[8]]),
        ((9,2),[[1,0],[2,0],[2,0],[3,0],[0,1],[1,1]],[[4,0],[2,1],[3,1]]),
        ((5,5),[[1,0],[2,0],[0,1],[0,2],[1,1],[1,1]],[[1,2],[2,1],[2,2]]),
        ((5,2,2),[[1,0,0],[0,1,0],[0,0,1],[2,0,0],[1,1,0],[1,0,1]],[[1,1,1],[2,1,0],[2,0,1]]),
        ((3,2,2,2),[[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,1,0,0],[1,0,1,0],[1,0,0,1]],[[1,1,1,0],[1,1,0,1],[1,0,1,1]])]
    # C6 disjoint union C6 as a rank-preserving bipartite graph.
    standard=(3,6,5,24,48,40);key=canonical_graph(standard,6)
    for shape,u,v in witnesses:
        rows,b=rank3_graph(encode(u,shape),encode(v,shape))
        assert canonical_graph(rows,b)==key
    return dict(seed_cases=tested,witnesses=5)

def diamond_counts(data,upper=True):
    els,covers,up=data;n=len(els)
    if not upper:
        rev=[[] for _ in els]
        for i,cs in enumerate(covers):
            for j in cs:rev[j].append(i)
        down=[1<<i for i in range(n)]
        for i,cs in enumerate(covers):
            for j in cs:down[j]|=down[i]
        covers=rev;up=down
    forks=0;bound_pairs=0;total=True;glob=True
    for cs in covers:
        for x,y in combinations(cs,2):
            forks+=1;common=set(covers[x])&set(covers[y])
            glob &= bool(common)
            for v in bits(up[x]&up[y]):
                bound_pairs+=1
                if not any(up[w]>>v&1 for w in common):total=False
    return dict(forks=forks,bound_pairs=bound_pairs,global_diamond=bool(glob),total_diamond=bool(total))

def is_lattice(data):
    els,_,up=data
    for i in range(len(els)):
        for j in range(i+1,len(els)):
            common=up[i]&up[j]
            first=next(bits(common))
            if up[first]&common != common:return False
    # A finite bounded poset with all binary joins also has all meets.
    return True

def small_order_checks():
    positive=((2,),(3,),(4,),(2,1),(2,2))
    negative=((5,),(3,1),(2,1,1))
    for s in positive+negative:
        d=full_poset(vector_bottom(s));assert is_lattice(d)==(s in positive),s
    bases=[((7,),True,15,19,60),((4,2),True,29,82,237),((2,2,2),True,66,342,1116),((7,),False,15,19,97),((4,1),False,12,16,43),((1,1,1),False,5,3,3)]
    output=[]
    for s,direction,n,f,b in bases:
        d=full_poset(vector_bottom(s));r=diamond_counts(d,direction)
        assert len(d[0])==n and r['total_diamond'] and (r['forks'],r['bound_pairs'])==(f,b)
        output.append(dict(shape=s,upper=direction,**r))
    uneg=((8,),(5,1),(4,1,1),(3,3),(3,2,1),(2,2,1,1))
    lneg=((8,),(5,1),(2,2),(2,1,1),(1,1,1,1))
    for s in uneg:
        r=diamond_counts(full_poset(vector_bottom(s)));assert not r['total_diamond'] and r['global_diamond']
    for s in lneg:
        assert not diamond_counts(full_poset(vector_bottom(s)),False)['total_diamond']
    for s in ((2,2),(2,1,1),(1,1,1,1)):
        assert not diamond_counts(full_poset(vector_bottom(s)),False)['global_diamond']
    for m in range(1,7):
        if m==1:u=(1,1,1);v=(3,)
        elif m==2:u=(1,1,3);v=(5,)
        else:
            spectators=(3,5,6)[:m-3];u=(1,2,4)+spectators;v=(7,)+spectators
        d=interval_data(u,v)
        assert len(d[0])==m+2 and mobius_column(d)[0]==m-1
    polys={}
    for s,expected in [((1,),[1]),((2,1),[1,-2,1]),((2,2),[-1,3,-3,1]),((3,1),[-1,2,-2,1]),((2,1,1),[-3,6,-4,1])]:
        d=full_poset(vector_bottom(s));mu={0:1}
        for j in range(1,len(d[0])):mu[j]=-sum(c for i,c in mu.items() if d[2][i]>>j&1)
        coeff=[0]*sum(s)
        for i,c in mu.items():coeff[len(d[0][i])-1]+=c
        assert coeff==expected,(s,coeff)
        polys[str(s)]=coeff
    return dict(lattice_cases=8,diamond_bases=output,rank_two_widths=list(range(1,7)),polynomials=polys)

def boundary_combinatorics():
    bad=((20,),(12,2),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3),(5,4,4,2))
    maxima=((19,),(11,4),(5,4,4),(7,2,2,2),(6,4,2,2),(5,4,3,2),(4,4,4,2))
    def le(a,b):return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))
    def cores(maxpart,length):
        yield ()
        if length:
            for first in range(2,maxpart+1):
                for tail in cores(first,length-1):yield (first,)+tail
    count=0
    for shape in cores(20,4):
        avoiding=not any(le(f,shape) for f in bad)
        dominated=any(le(shape,m) for m in maxima)
        assert avoiding==dominated,shape
        count+=1
    for f in bad:
        for i in range(len(f)):
            p=list(f);p[i]-=1;p=tuple(sorted((x for x in p if x>1),reverse=True))
            assert any(le(p,m) for m in maxima),(f,p)
    return dict(bounded_shapes=count,obstructions=len(bad),maxima=len(maxima))

def recurrence_checks():
    shapes=((4,1),(3,2,1),(2,2,2),(5,3),(4,4))
    tested=0;fast_pairs=0
    for shape in shapes:
        d=full_poset(vector_bottom(shape));els,covers,up=d;radix=max(shape)+1
        fast=all_signs(d,shape=shape,verify_values=True)
        fast_pairs+=fast["computed_pairs"]
        marked=[]
        for p in els:
            row=[]
            for c in range(len(shape)):
                carriers=[x for x in p if x//radix**c%radix]
                row.append(carriers[0] if len(carriers)==1 else None)
            marked.append(row)
        for j in range(len(els)):
            vals=mobius_column(d,j)
            for i,value in vals.items():
                if i==j:continue
                for c,w in enumerate(marked[i]):
                    if w is not None and w!=marked[j][c]:
                        expected=-sum(vals[z] for z in covers[i] if z in vals and w not in els[z])
                        assert value==expected,(shape,i,j,c,value,expected)
                        tested+=1
    return dict(shapes=shapes,marked_recurrence_instances=tested,fast_incidence_pairs=fast_pairs)

# ---------------------------------------------------------------------------
# Checks for the appendix (classification beyond four repeated colours).
# They recompute the small finite inputs of the appendix.  They do NOT replay
# the six large all-interval audits or the (3,2^6) audit, which need the
# compiled orbit engines of the source reports (see the appendix).
F_A=((20,),(12,2),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3),(5,4,4,2))
FAMILY_CORES=((7,),(6,4),(5,4,3),(4,4,4))

def core_le(a,b):
    """Containment of decreasing shapes, after padding with zeros."""
    a=sorted(a,reverse=True);b=sorted(b,reverse=True)
    return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))

def extension_boundary():
    """Case distinctions of Theorem A.1 and the class condition of Lemma A.8."""
    maxima5=((19,),(11,4),(5,4,4),(7,2,2,2,2),(6,4,2,2,2),(5,4,3,2,2),(4,4,4,2,2))
    def cores(maxpart,length,lo=2):
        yield ()
        if length:
            for first in range(lo,maxpart+1):
                for tail in cores(first,length-1,lo):yield (first,)+tail
    total=0;avoiders=0
    for c in cores(19,5):
        avoiding=not any(core_le(f,c) for f in F_A)
        assert avoiding==any(core_le(c,m) for m in maxima5),c
        total+=1;avoiders+=avoiding
    assert (total,avoiders)==(33649,104),(total,avoiders)
    # Cores of mass at most 14 with at least six parts.
    six=sorted(c for c in cores(14,7) if len(c)>=6 and sum(c)<=14)
    assert six==sorted([(2,)*6,(3,)+(2,)*5,(4,)+(2,)*5,(3,3)+(2,)*4,(2,)*7]),six
    for c in six:
        assert not any(core_le(f,c) for f in F_A)
        assert set(c)=={2} or core_le(c,(7,)+(2,)*5) or c==(3,3,2,2,2,2)
    # Unrestricted length (Proposition 7.7), bounded: avoiding cores of length
    # at most eight with parts at most 20 lie below (19),(11,4),(5,4,4) or a
    # member of one of the four families.
    unrestricted=0
    for c in cores(20,8):
        avoiding=not any(core_le(f,c) for f in F_A)
        twos=len(c)
        dominated=any(core_le(c,m) for m in ((19,),(11,4),(5,4,4)))
        dominated|=any(core_le(c,k+(2,)*twos) for k in FAMILY_CORES)
        assert avoiding==dominated,c
        unrestricted+=1
    # Class condition of Lemma A.8: recoding a value c of mass >= 2 occurring n
    # times keeps the parts >= 3 inside a family core.
    subcores=sorted({tuple(sorted(s,reverse=True)) for k in FAMILY_CORES
                     for s in product(*(range(x+1) for x in k))
                     if s and all(x>=3 or x==0 for x in s) and any(s)})
    subcores=sorted({tuple(x for x in s if x) for s in subcores})
    assert len(subcores)==18,subcores
    triples=0
    for k in subcores:
        for c in product(*(range(x+1) for x in k)):
            if sum(c)<2:continue
            n=1
            while all(n*ci<=ki for ci,ki in zip(c,k)):
                parts=[ki-n*ci for ci,ki in zip(c,k)]+[n]
                big=tuple(sorted((p for p in parts if p>=3),reverse=True))
                assert any(core_le(big,f) for f in FAMILY_CORES),(k,c,n)
                triples+=1;n+=1
    return dict(length5_cores=total,length5_avoiders=avoiders,mass14_six_part=len(six),
                length8_cores=unrestricted,class_subcores=len(subcores),class_triples=triples)

def template_polynomial(kappa):
    """Coefficients of T_kappa(z) in (A.3), by exact power-series products."""
    dims=[x+1 for x in kappa];K=sum(kappa)
    cells=list(product(*(range(d) for d in dims)))
    f={cell:[0]*(K+1) for cell in cells};f[(0,)*len(kappa)][0]=1
    for c in cells:
        if not any(c):continue
        h=(math.prod(x+1 for x in c)+int(all(x%2==0 for x in c)))//2
        # (1-x^c)^(-1): cells in lexicographic order, so k-c is already updated.
        for k in cells:
            src=tuple(a-b for a,b in zip(k,c))
            if min(src)>=0:
                fk=f[k];fs=f[src]
                for t in range(K+1):fk[t]+=fs[t]
        for _ in range(h):
            for k in cells:
                src=tuple(a-b for a,b in zip(k,c))
                if min(src)>=0:
                    fk=f[k];fs=f[src]
                    for t in range(K,0,-1):fk[t]+=fs[t-1]
    return f[tuple(kappa)]

def normal_source_orbits(kappa,m):
    """Direct count of normal lower endpoints of V_(kappa,2^m) up to doubled colours."""
    shape=tuple(kappa)+(2,)*m;radix=max(shape)+1;d=len(kappa)
    els=full_poset(vector_bottom(shape),False)[0]
    def dec(x):return tuple(x//radix**i%radix for i in range(len(shape)))
    seen=set()
    for p in els:
        blocks=[dec(x) for x in p]
        if any(sum(b[d:])>1 for b in blocks):continue
        key=min(tuple(sorted(b[:d]+tuple(b[d+s] for s in perm) for b in blocks)) for perm in permutations(range(m)))
        seen.add(key)
    return len(seen)

def vector_partition_count(shape):
    """Number of elements of V_shape, from the product of (1-x^b)^(-1) over b."""
    dims=[x+1 for x in shape];f=defaultdict(int);f[(0,)*len(shape)]=1
    for c in product(*(range(d) for d in dims)):
        if not any(c):continue
        for k in product(*(range(ci,x+1) for ci,x in zip(c,shape))):
            f[k]+=f[tuple(a-b for a,b in zip(k,c))]
    return f[tuple(shape)]

def extension_templates():
    expected={(7,):233,(6,4):28133,(5,4,3):1916320,(4,4,4):2203809}
    out={}
    for k,total in expected.items():
        p=template_polynomial(k)
        assert sum(p)==total,(k,sum(p))
        assert all(x==0 for x in p[sum(k)+1:])
        out[str(k)]=sum(p)
    p7=template_polynomial((7,))
    assert p7==[15,58,74,50,23,9,3,1],p7
    direct={}
    for k,m,expect in (((3,),1,9),((3,),2,12),((3,),3,13),((4,),2,26)):
        p=template_polynomial(k);n=normal_source_orbits(k,m)
        assert n==expect==sum(p[:m+1]),(k,m,n,p)
        direct['%s,m=%d'%(k,m)]=n
    # Element counts of the audited shapes of Proposition A.2 and A.12.
    sizes={(7,2,2,2,2,2):12466025,(6,4,2,2,2):1862725,(5,4,3,2,2):2721664,(4,4,4,2,2):3074371,
           (3,3,2,2,2,2):1622191,(3,2,2,2,2,2,2):14160253}
    counts={}
    for shape,n in sizes.items():
        c=vector_partition_count(shape);assert c==n,(shape,c);counts[','.join(map(str,shape))]=c
    assert vector_partition_count((4,4,4,2))==127750 and vector_partition_count((7,2,2,2))==22699
    return dict(totals=out,T7=p7,direct_orbits=direct,audited_shape_elements=counts)

def bottom_column(data):
    """mu(bottom,z) for every z, by grouped bitset counts (index 0 is bottom)."""
    els,cov,_=data;n=len(els)
    down=[1<<i for i in range(n)]
    for i,cs in enumerate(cov):
        for j in cs:down[j]|=down[i]
    values=[0]*n;values[0]=1;groups={1:1}
    for j in range(1,n):
        mask=down[j]&~(1<<j)
        c=-sum(val*popcount(mask&g) for val,g in groups.items())
        values[j]=c
        if c:groups[c]=groups.get(c,0)|(1<<j)
    return values

def fibre_source(blocks,d,m):
    """The source W' and substitution L of Theorem A.3 for one lower endpoint."""
    k=len(blocks);parent=list(range(k));loops=set();edges=defaultdict(list)
    def find(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    for s in range(m):
        carriers=[i for i,b in enumerate(blocks) for _ in range(b[d+s])]
        if carriers[0]==carriers[1]:loops.add(carriers[0])
        else:parent[find(carriers[0])]=find(carriers[1])
    comp=defaultdict(list)
    for i in range(k):comp[find(i)].append(i)
    touched=[i for i,b in enumerate(blocks) if any(b[d:])]
    pure=[i for i in range(k) if i not in touched]
    paired=[];fresh=[]
    for root,vs in comp.items():
        if not any(i in touched for i in vs):continue
        if len(vs)==2 and not (set(vs)&loops):paired.append(vs)
        else:fresh.extend(vs)
    width=d+len(paired)+len(fresh);images=[]
    new=[None]*k
    for i in pure:new[i]=blocks[i][:d]+(0,)*(width-d)
    for j,(a,b) in enumerate(paired):
        img=[0]*(d+m)
        for s in range(m):
            if blocks[a][d+s]:img[d+s]=1
        images.append(tuple(img))
        for i in (a,b):
            row=[0]*width;row[:d]=blocks[i][:d];row[d+j]=1;new[i]=tuple(row)
    for j,i in enumerate(fresh):
        images.append(blocks[i])
        row=[0]*width;row[d+len(paired)+j]=1;new[i]=tuple(row)
    def L(w):
        out=list(w[:d])+[0]*m
        for j,img in enumerate(images):
            if w[d+j]:
                for t in range(d+m):out[t]+=w[d+j]*img[t]
        return tuple(out)
    assert sorted(map(L,new))==sorted(blocks)
    return new,L,len(paired),len(fresh)

def extension_fibre():
    """Identity (A.1) on every nontrivially reducing lower endpoint of small shapes."""
    shapes=((3,2,2),(4,2,2),(3,3,2),(3,2,2,2),(3,3,2,2),(2,2,2,2))
    stats=Counter()
    for shape in shapes:
        d=sum(1 for x in shape if x>2);m=len(shape)-d;radix=max(shape)+1
        assert all(x==2 for x in shape[d:])
        els=full_poset(vector_bottom(shape),False)[0]
        def dec(x,r=radix,w=len(shape)):return tuple(x//r**i%r for i in range(w))
        for p in els:
            blocks=[dec(x) for x in p]
            if all(sum(b[d:])<=1 for b in blocks):continue
            new,L,mp,f=fibre_source(blocks,d,m)
            assert mp<=m-1
            content=tuple(map(sum,zip(*new)));r2=max(content)+1
            def enc(w,r=r2):return sum(x*r**i for i,x in enumerate(w))
            def dec2(x,r=r2,w=len(content)):return tuple(x//r**i%r for i in range(w))
            source=full_poset(tuple(sorted(enc(w) for w in new)),False)
            target=full_poset(p,False)
            mu_s=bottom_column(source);mu_t=bottom_column(target)
            tix={q:i for i,q in enumerate(target[0])};sums=Counter()
            for a,val in zip(source[0],mu_s):
                img=tuple(sorted(sum(x*radix**i for i,x in enumerate(L(dec2(y)))) for y in a))
                assert img in tix and len(img)==len(a)
                sums[tix[img]]+=val
            hit=set(tix[tuple(sorted(sum(x*radix**i for i,x in enumerate(L(dec2(y)))) for y in a))] for a in source[0])
            assert len(hit)==len(target[0])
            for j,val in enumerate(mu_t):assert sums[j]==val,(shape,p,j)
            stats['sources']+=1;stats['target_strict']+=len(target[0])-1;stats['source_strict']+=len(source[0])-1
    assert (stats['sources'],stats['target_strict'],stats['source_strict'])==(6071,279368,282858),stats
    return dict(shapes=[list(s) for s in shapes],**stats)

def double_detachment_instances(shape):
    d=sum(1 for x in shape if x>2);radix=max(shape)+1;instances=0;zeros=0
    data=full_poset(vector_bottom(shape));els=data[0];index={p:i for i,p in enumerate(els)}
    units=[radix**s for s in range(d,len(shape))]
    for j,v in enumerate(els):
        col=None
        for x in units:
            if x in v or 2*x in v:continue
            if col is None:col=mobius_column(data,j)
            for i in col:
                W=els[i]
                if len(W)-len(v)<3 or W.count(x)<2:continue
                rest=list(W);rest.remove(x);rest.remove(x)
                attach=set();cross=set()
                for t in range(len(rest)):
                    if t and rest[t]==rest[t-1]:continue
                    attach.add(tuple(sorted(rest[:t]+rest[t+1:]+[rest[t]+x,x])))
                for s,t in combinations(range(len(rest)),2):
                    q=list(rest);q[s]+=x;q[t]+=x;cross.add(tuple(sorted(q)))
                a=[col[index[z]] for z in attach if index[z] in col]
                c=[col[index[z]] for z in cross if index[z] in col]
                assert col[i]==-sum(a)-sum(c),(shape,W,v,x)
                instances+=1;zeros+=col[i]==0
    return instances,zeros

def extension_double_detachment():
    """Identity (A.5) exhaustively on small shapes, and the (12,2) decomposition."""
    shapes=((3,2),(4,2),(5,2),(6,2),(8,2),(2,2,2),(3,2,2),(4,2,2),(3,3,2),(5,2,2),(3,2,2,2))
    runs=[double_detachment_instances(s) for s in shapes]
    instances=sum(r[0] for r in runs);zero_values=sum(r[1] for r in runs)
    assert instances==36677,instances
    extra=((4,4,2),(7,2,2),(3,3,2,2))
    extra_instances=sum(double_detachment_instances(s)[0] for s in extra)
    # The (12,2) witness: 5 = -(19+36) - (-19-32-9).
    shape=(12,2);u=encode([[1,0]]*6+[[2,0]]*3+[[0,1]]*2,shape);v=encode([[5,1],[7,1]],shape)
    data=interval_data(u,v);col=mobius_column(data);els=data[0];index={p:i for i,p in enumerate(els)}
    x=13;rest=list(u);rest.remove(x);rest.remove(x)
    attach={tuple(sorted(rest[:t]+rest[t+1:]+[rest[t]+x,x])) for t in range(len(rest))}
    cross=set()
    for s,t in combinations(range(len(rest)),2):
        q=list(rest);q[s]+=x;q[t]+=x;cross.add(tuple(sorted(q)))
    a=sorted(col[index[z]] for z in attach if z in index)
    c=sorted(col[index[z]] for z in cross if z in index)
    assert col[0]==5 and a==[19,36] and c==[-32,-19,-9],(col[0],a,c)
    return dict(shapes=[list(s) for s in shapes],instances=instances,zero_value_instances=zero_values,extra_shapes=[list(s) for s in extra],extra_instances=extra_instances,witness_12_2=dict(mu=5,attaching=a,crossing=c))

def chain_counts(up,mask):
    """Numbers of chains with 1,2,... vertices in the subposet on the indices in
    mask, with the order induced from the up-bitsets (not from covers)."""
    counts=[];f={i:1 for i in bits(mask)}
    while f:
        counts.append(sum(f.values()))
        g=defaultdict(int)
        for i,c in f.items():
            for j in bits(up[i]&mask&~(1<<i)):g[j]+=c
        f=dict(g)
    return counts

def extension_burnside():
    """The chain-lift correction (A.4) for the three appending failures."""
    expected={'12_2':(-102,-4,-53,58,5),'8_2_2':(-6,0,-3,4,1),'5_4_4_2':(-1,-1,-1,2,1)}
    cases=[('_'.join(map(str,c['shape'])),tuple(c['shape']),c['lower'],c['upper'],c['split_colour'],expected['_'.join(map(str,c['shape']))])
           for c in json.loads((ROOT/'certificates/extension.json').read_text())['burnside_cases']]
    out={}
    for name,shape,lower,upper,k,expected in cases:
        u=encode(lower,shape);v=encode(upper,shape)
        data=interval_data(u,v);els=data[0];mu=mobius_column(data)[0]
        radix=max(shape)+1;width=len(shape)
        def dec(x):return tuple(x//radix**i%radix for i in range(width))
        # Split coordinate k into two simple colours placed last.
        sw=width+1;sr=radix
        def enc(w):return sum(x*sr**i for i,x in enumerate(w))
        def lifts(p):
            blocks=[dec(x) for x in p];rows=set()
            carriers=[i for i,b in enumerate(blocks) for _ in range(b[k])]
            for first,second in ((0,1),(1,0)):
                new=[list(b[:k]+b[k+1:])+[0,0] for b in blocks]
                new[carriers[first]][-2]+=1;new[carriers[second]][-1]+=1
                rows.add(tuple(sorted(enc(w) for w in new)))
            return rows
        open_part=[p for p in els if p!=u and p!=v]
        P=sorted({q for p in open_part for q in lifts(p)},key=lambda p:(-len(p),p))
        dataP=poset_data(P)
        def tau(p):
            out=[]
            for x in p:
                w=[x//sr**i%sr for i in range(sw)];w[-2],w[-1]=w[-1],w[-2];out.append(enc(w))
            return tuple(sorted(out))
        # The fixed points need not be convex in P, so their order is induced.
        fixed=sum(1<<i for i,p in enumerate(P) if tau(p)==p)
        dataI=poset_data(sorted(open_part,key=lambda p:(-len(p),p)))
        cI=chain_counts(dataI[2],(1<<len(open_part))-1)
        cP=chain_counts(dataP[2],(1<<len(P))-1);cF=chain_counts(dataP[2],fixed)
        def chi(c):return -1+sum((-1)**i*x for i,x in enumerate(c))
        E2=chi(cP)+chi(cF);assert E2%2==0,(name,cI,cP,cF,mu);E=E2//2
        excess=[]
        for i in range(len(cI)):
            orbits=(cP[i]+(cF[i] if i<len(cF) else 0));assert orbits%2==0
            excess.append(orbits//2-cI[i])
        correction=sum((-1)**(i+1)*x for i,x in enumerate(excess))
        assert chi(cI)==mu and E+correction==mu,(name,cI,cP,cF,chi(cI),mu,E,correction,excess)
        assert (chi(cP),chi(cF),E,correction,mu)==expected,(name,chi(cP),chi(cF),E,correction,mu)
        if name=='5_4_4_2':
            assert cI==[38,180,264,120] and cP==[76,364,528,240] and cF==[] and excess==[0,2,0,0]
        out[name]=dict(interval=len(els),preimage=len(P),fixed=popcount(fixed),chains_I=cI,chains_P=cP,
                       chains_fixed=cF,E=E,correction=correction,mu=mu)
    return out

def audit():
    import hashlib,re
    manifest=json.loads((ROOT/'certificate_manifest.json').read_text())
    for name,meta in manifest.items():
        payload=(ROOT/name).read_bytes()
        assert len(payload)==meta['bytes'] and hashlib.sha256(payload).hexdigest()==meta['sha256'],name
    paper=(ROOT/'paper.md').read_text()
    author="Produced by AI systems (OpenAI Codex as author, Anthropic Claude as referee, reviser and coordinator); see Section 'Provenance and reliability'"
    assert author in paper and '2026-12-15' in paper
    assert '$$' not in paper and '\\[' not in paper and '\\]' not in paper
    assert 'REPLAY_LINE' not in paper and 'RECORDED_RUNS' not in paper
    fence=False;kind=None
    for line in paper.splitlines():
        if line.startswith('```'):
            if not fence:
                kind=line[3:];assert kind in ('math','sh','text')
            else:assert line=='```'
            fence=not fence
        if not fence and line.startswith('|'):
            for m in re.findall(r'\$([^$]+)\$',line):assert '|' not in m,line
        if not fence and not line.startswith('```'):
            # GitHub's Markdown pass may eat the backslash in these escapes
            # inside inline mathematics; displays use math fences instead.
            for m in re.findall(r'\$([^$]+)\$',line):
                assert not re.search(r'\\[{}#]',m),line
    assert not fence
    # Privacy audit: match path forms and email addresses, not mathematical names.
    for path in ROOT.rglob('*'):
        if path.is_file() and path.suffix in ('.md','.py','.json','.txt'):
            text=path.read_text()
            assert not re.search(r'/(?:Users|home)/[^\s]+',text),path.name
            assert not re.search(r'[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}',text),path.name
    total=sum(p.stat().st_size for p in ROOT.rglob('*') if p.is_file())
    assert total<15_000_000,total
    return dict(manifest_entries=len(manifest),folder_bytes=total,source_rendering='pass',privacy='pass')

def run_check(name):
    simple={'small_order':small_order_checks,'rank3':rank3_census,'disconnected':disconnected_checks,'scalar_positive':scalar_checks,'sign_witnesses':sign_witnesses,'scalar_negative':scalar_negative,'boundary':boundary_combinatorics,'audit':audit,'recurrence':recurrence_checks}
    if name.startswith('positive_'):return positive_check(tuple(map(int,name.split('_')[1:])))
    if name=='rank3_reduction':return rank3_reduction(False)
    if name=='rank3_reduction_full':return rank3_reduction(True)
    if name.startswith('extension_'):
        # Appendix checks: the expected results are recorded in the certificate.
        result=json.loads(json.dumps({'extension_boundary':extension_boundary,'extension_templates':extension_templates,
            'extension_fibre':extension_fibre,'extension_double_detachment':extension_double_detachment,
            'extension_burnside':extension_burnside}[name]()))
        cert=json.loads((ROOT/'certificates/extension.json').read_text())
        assert cert['obstructions_A']==[list(x) for x in F_A] and cert['family_cores']==[list(x) for x in FAMILY_CORES]
        assert result==cert['results'][name],(name,result)
        return result
    result=simple[name]()
    file={'small_order':'small_order.json','disconnected':'disconnected.json','scalar_positive':'scalar_positive.json'}.get(name)
    if file:
        expected=json.loads((ROOT/'certificates'/file).read_text())['result']
        assert json.loads(json.dumps(result))==expected
    return result

if __name__=='__main__':
    import resource,platform
    started=time.monotonic();name=sys.argv[1]
    try:
        result=run_check(name)
        peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if platform.system()!='Darwin':peak*=1024
        assert peak<4_000_000_000,('memory limit',peak)
        print(json.dumps(dict(check=name,result=result,seconds=round(time.monotonic()-started,3),peak_rss_bytes=peak),sort_keys=True))
    except Exception as exc:
        print(json.dumps(dict(check=name,error=repr(exc),seconds=round(time.monotonic()-started,3))))
        sys.exit(1)
