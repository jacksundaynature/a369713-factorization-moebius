"""Independent finite checks from multiset packing and equivalence definitions."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement
import json

def sub(a, b):
    c = Counter(a)
    c.subtract(b)
    if min(c.values(), default=0) < 0:
        return None
    return tuple(sorted(c.elements()))

def contained(a, b):
    return sub(b, a) is not None

def overlap(a, b):
    return sum((Counter(a) & Counter(b)).values()) >= 2

@lru_cache(None)
def subsets(a):
    c = Counter(a)
    keys = sorted(c)
    return tuple(tuple(x for x, n in zip(keys, ns) for _ in range(n))
                 for ns in product(*(range(c[x]+1) for x in keys)))

@lru_cache(None)
def down_class(a):
    if not a:
        return frozenset([()])
    ans = set(down_class(a[1:]))  # The first occurrence remains single.
    for g in subsets(a):
        if len(g) >= 2 and a[0] in g:
            for f in down_class(sub(a, g)):
                ans.add(tuple(sorted((g,) + f)))
    return frozenset(ans)

@lru_cache(None)
def down(f):
    ans = {()}
    for g in f:
        ans = {tuple(sorted(a+b)) for a in ans for b in down_class(g)}
    return frozenset(ans)

@lru_cache(None)
def realizations(w, y):
    if not y:
        return frozenset([()]) if not w else frozenset()
    ans = set()
    for g in subsets(w):
        if g and sum(g) == y[0]:
            for r in realizations(sub(w, g), y[1:]):
                ans.add(tuple(sorted((g,) + r)))
    return frozenset(ans)

def content(f):
    return tuple(sorted(x for g in f for x in g))

def eqkey(w, f):
    return tuple(sorted(sub(w, content(f)) + tuple(map(sum, f))))

def restriction(f, u):
    return tuple(g for g in f if any(contained(g, p) for p in u))

def u1(u, rs):
    for r in rs:
        if contained(u, r):
            if any(overlap(a,b) for a in sub(r,u) for b in u):
                return False
        elif any(overlap(a,b) for a in r for b in u):
            return False
    return True

def u2(u, rs, fibres):
    for fs in fibres.values():
        fs = [f for f in fs if f not in rs]
        for f in fs:
            for h in fs:
                a,b = restriction(f,u),restriction(h,u)
                if a != b and not (a in ((),u) and b in ((),u)):
                    return False, (f,h,a,b)
    return True, None

def build(w,y):
    w,y=tuple(sorted(w)),tuple(sorted(y))
    rs=realizations(w,y)
    assert rs and all(all(len(g)>=2 for g in r) for r in rs)
    ds=set().union(*(down(r) for r in rs))
    ms=sorted(set(g for f in ds for g in f))
    assert all(sum(g) not in w for g in ms)
    fibres=defaultdict(list)
    for f in sorted(ds):
        fibres[eqkey(w,f)].append(f)
    return w,rs,ds,ms,fibres

def pair_checks(data):
    w,rs,ds,ms,fibres=data
    ps=[g for g in ms if len(g)==2]
    count=0
    for u in combinations_with_replacement(ps,2):
        if any(contained(u,r) for r in rs) and u1(u,rs):
            assert u2(u,rs,fibres)[0], (w,u)
            count+=1
    return count

def expansion(g):
    c=Counter(g)
    apex=[v for v,n in c.items() if n>=2]
    if len(apex)!=1:
        return None
    u=apex[0]
    if len(g)==3:
        return tuple(sorted(((u,u),sub(g,(u,)))))
    if len(g)==4 and c[u]>=3:
        return tuple(sorted(((u,u),sub(g,(u,)))))
    return None

def rewrite(f,x):
    return tuple(sorted(h for g in f for h in (expansion(g) if g in x else (g,))))

def admissible(x, data):
    w,rs,ds,ms,fibres=data
    for g in x:
        e=expansion(g)
        if e is None or e in ds:
            return False
        apex=max(Counter(g),key=Counter(g).get)
        for r in rs:
            if g in r:
                for c in sub(r,(g,)):
                    if c.count(apex)>1 or (len(g)==3 and len(set(g))==2 and overlap(c,g)):
                        return False
            for c in r:
                if contained(g,c) and (c not in x or not (c==g or g==(apex,)*3 and len(c)==4 and c.count(apex)==3)):
                    return False
        if len(g)==4 and len(set(g))==2 and (apex,)*3 not in x:
            return False
    return True

def automorphisms(data):
    w,rs,ds,ms,fibres=data
    fs=sorted(ds)
    ids={f:i for i,f in enumerate(fs)}
    n=len(fs)
    order=[[f in down(h) for h in fs] for f in fs]
    eq=[[eqkey(w,f)==eqkey(w,h) for h in fs] for f in fs]
    colours=[(sum(order[i]),sum(row[i] for row in order),sum(eq[i])) for i in range(n)]
    candidates=[[j for j in range(n) if colours[i]==colours[j]] for i in range(n)]
    def enumerate_maps(mapping,used):
        if len(mapping)==n:
            yield dict(mapping)
            return
        def options(i):
            return [j for j in candidates[i] if j not in used and all(
                order[i][k]==order[j][v] and order[k][i]==order[v][j] and eq[i][k]==eq[j][v]
                for k,v in mapping.items())]
        available=[(options(i),i) for i in range(n) if i not in mapping]
        opts,i=min(available,key=lambda t:len(t[0]))
        for j in opts:
            mapping[i]=j
            yield from enumerate_maps(mapping,used|{j})
            del mapping[i]
    results=[]
    for m in enumerate_maps({},set()):
        a={f:fs[m[i]] for f,i in ids.items()}
        inv={v:k for k,v in a.items()}
        x={g for g in ms if len(a[(g,)])!=1}
        xp={g for g in ms if len(inv[(g,)])!=1}
        assert admissible(x,data) and admissible(xp,data)
        psi={g:a[(g,)][0] for g in ms if g not in x}
        assert set(psi.values())==set(ms)-xp and len(set(psi.values()))==len(psi)
        for f in ds:
            assert tuple(sorted(psi[g] for g in rewrite(f,x)))==rewrite(a[f],xp)
        # Check (a) in both directions by enumerating lower families of every group.
        for g in psi:
            assert {tuple(sorted(psi[h] for h in f)) for f in down((g,))}==set(down((psi[g],)))
        assert {rewrite(a[r],xp) for r in rs}=={tuple(sorted(psi[g] for g in rewrite(r,x))) for r in rs}
        results.append({'X':sorted(x),'Xp':sorted(xp),'realizations':[a[r] for r in sorted(rs)]})
    return results

def main():
    result={}
    for name,w,y in [
        ('correction',[3,12,12,15,16,16,21,22,23],[24,35,38,43]),
        ('I4',[3,3,5,5,7],[10,13]),
        ('single_U2_failure',[4,7,7,10,10,24,24,27],[14,44,55])]:
        data=build(w,y)
        w,rs,ds,ms,fibres=data
        row={'realizations':sorted(rs),'groups':len(ms),'families':len(ds),
             'U1_two_pair_units':pair_checks(data)}
        if name=='correction':
            u=((3,16,16),)
            v=((12,12),(15,23))
            assert u1(u,rs) and u1(v,rs) and u2(u,rs,fibres)[0] and u2(v,rs,fibres)[0]
            forward={():(),((3,16),):((12,12),),((16,16),):((15,23),),u:v}
            backward={b:a for a,b in forward.items()}
            def alpha(f):
                fu,fv=restriction(f,u),restriction(f,v)
                rest=tuple(g for g in f if g not in fu and g not in fv)
                return tuple(sorted(rest+forward[fu]+backward[fv]))
            assert {alpha(f) for f in ds}==ds
            for f in ds:
                assert {alpha(h) for h in down(f)}==set(down(alpha(f)))
                for h in ds:
                    assert (eqkey(w,f)==eqkey(w,h))==(eqkey(w,alpha(f))==eqkey(w,alpha(h)))
            row['swap_verified_ordered_pairs']=len(ds)**2
        elif name=='I4':
            row['automorphisms']=automorphisms(data)
        else:
            u=((10,10,24),)
            assert u1(u,rs)
            ok,witness=u2(u,rs,fibres)
            assert not ok
            row['U2_counterexample']={'families_and_restrictions':witness,'common_partition':eqkey(w,witness[0])}
        result[name]=row
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
