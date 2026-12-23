"""Independent finite checks from multiset partitions; no author imports."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
import signal
import sys
import time

signal.alarm(58)
START = time.monotonic()

def canon(xs):
    return tuple(sorted(xs))

def content(f):
    return canon(x for g in f for x in g)

def sums(f):
    return canon(map(sum, f))

@lru_cache(None)
def subsets(g):
    c = Counter(g)
    items = sorted(c.items())
    return tuple(tuple(x for (x, _), n in zip(items, ns) for _ in range(n))
                 for ns in product(*(range(n + 1) for _, n in items)))

def subtract(a, b):
    c = Counter(a)
    c.subtract(b)
    assert min(c.values(), default=0) >= 0
    return tuple(sorted(c.elements()))

@lru_cache(None)
def target_subsets(g, target):
    items = sorted(Counter(g).items(), reverse=True)
    out = []
    def rec(i, remaining, chosen):
        if remaining == 0:
            out.append(canon(chosen))
            return
        if i == len(items):
            return
        x, n = items[i]
        for k in range(min(n, remaining // x) + 1):
            rec(i + 1, remaining - k*x, chosen + (x,)*k)
    rec(0, target, ())
    return tuple(out)

@lru_cache(None)
def realizations(W, y):
    if not y:
        return ((),) if not W else ()
    if sum(W) != sum(y):
        return ()
    if len(y) == 1:
        return ((W,),)
    out = set()
    for g in target_subsets(W, y[0]):
        for rest in realizations(subtract(W, g), y[1:]):
            out.add(canon((g,) + rest))
    return tuple(sorted(out))

@lru_cache(None)
def below_class(g):
    if not g:
        return frozenset(((),))
    x, rest = g[0], g[1:]
    out = set()
    for h in subsets(rest):
        block = (x,) + h
        for f in below_class(subtract(rest, h)):
            out.add(canon(f + ((block,) if len(block) >= 2 else ())))
    return frozenset(out)

def families(rs):
    out = set()
    for r in rs:
        for fs in product(*(below_class(g) for g in r)):
            out.add(canon(g for f in fs for g in f))
    return out

def groups(rs):
    return set(h for r in rs for g in r for h in subsets(g) if len(h) >= 2)

def equiv_key(f):
    return content(f), sums(f)

def check_fibres(fs, fn):
    forward, backward = {}, {}
    images = set()
    for f in fs:
        h = fn(f)
        images.add(h)
        a, b = equiv_key(f), equiv_key(h)
        assert forward.setdefault(a, b) == b
        assert backward.setdefault(b, a) == a
    assert len(images) == len(fs)
    return images, len(forward)

E = ((38,43,70,155), (38,77,119), (40,114), (76,118))
u = 116

def report(name, W, y, u=u, v=None, expected=None, show=True):
    rs = realizations(canon(W), canon(y))
    fs = families(rs)
    ms = groups(rs)
    g = (u,u,u,v) if v else (u,u,u)
    types = {h for h in subsets(g) if h.count(u) >= 2}
    c1 = all(r.count(g) == 1 and all(h == g or h.count(u) <= 1 for h in r) for r in rs)
    collisions = sorted((a,b) for a in types & ms for b in ms-types if sum(a) == sum(b))
    sf = not any(sum(h) in W for h in ms)
    data = dict(name=name, realizations=len(rs), families=len(fs), groups=len(ms),
                sum_free=sf, C1=c1, C2=not collisions, collisions=collisions,
                without_uu=sum((u,u) not in r for r in rs))
    if show:
        data['realization_list'] = rs
    if expected:
        assert (len(rs), len(fs)) == expected
    print(json.dumps(data), flush=True)
    return rs, fs

def pair_from_classes(r):
    return content(r), sums(r)

def split_pair(W, y, v):
    return canon(W + (u,)), canon(subtract(y, (3*u+v,)) + (2*u,2*u+v))

@lru_cache(None)
def packs(f, capacities):
    if not f:
        return True
    h, rest = f[-1], f[:-1]
    for c in set(capacities):
        if not (Counter(h) - Counter(c)):
            remaining = list(capacities)
            remaining.remove(c)
            rem = subtract(c,h)
            if len(rem) >= 2:
                remaining.append(rem)
            if packs(rest,canon(remaining)):
                return True
    return False

@lru_cache(None)
def lower_covers(f):
    out = set()
    for g in set(f):
        rest = list(f)
        rest.remove(g)
        for h in subsets(g):
            if not h or h == g:
                continue
            k = subtract(g,h)
            out.add(canon(rest + ([h] if len(h)>1 else []) + ([k] if len(k)>1 else [])))
    return frozenset(out)

NEW = {38:380003,43:430007,70:700027,155:1550081,77:770039,
       119:1190029,40:400031,114:1140053,76:760043,118:1180049}

def rename_family(f, d):
    return canon(canon(d.get(x,x) for x in h) for h in f)

def expand_family(f,v):
    out=[]
    for h in f:
        if h == (u,u,u): out.extend(((u,u),(u,u)))
        elif h == (u,u,u,v): out.extend(((u,u),(u,u,v)))
        else: out.append(h)
    return canon(out)

def check_map(fs, target, fn, check_covers=False):
    image,nq = check_fibres(fs,fn)
    assert image == target
    if check_covers:
        assert all({fn(h) for h in lower_covers(f)} == set(lower_covers(fn(f))) for f in fs)
    return nq

def separated(rs,fs,W,v,uu=u):
    g=canon((uu,uu,uu,v))
    ms=groups(rs)
    types={h for h in subsets(g) if h.count(uu)>=2}
    c1=all(r.count(g)==1 and all(h==g or h.count(uu)<=1 for h in r) for r in rs)
    c2=not any(sum(h)==sum(k) for h in types & ms for k in ms-types)
    r=rs[0]
    y=sums(r)
    rsplit=realizations(canon(W+(uu,)),canon(subtract(y,(sum(g),))+(2*uu,2*uu+v)))
    mp=groups(rsplit)
    a,b=(uu,uu),canon((uu,uu,v))
    c3=all(r.count(a)==r.count(b)==1 and all(h in (a,b) or h.count(uu)<=1 for h in r) for r in rsplit)
    c3=c3 and not any(sum(h)==sum(k) for h in types & mp for k in mp-types)
    return dict(C1=c1,C2=c2,C3=c3,split_realizations=len(rsplit))

def t8_map():
    v=10007
    w=2*v-u
    core=canon(((u,u,u,v),(u,v,w),(u,w),(v,v),(v,v,v)))
    W,y=pair_from_classes(E+core)
    rs=realizations(canon(W),canon(y))
    fs=families(rs)
    r1=rename_family(E+core,NEW)
    W1,y1=pair_from_classes(r1)
    rs1,fs1=report('T8.A1',W1,y1,v=v,expected=(3,127200),show=True)
    WB,yB=split_pair(W1,y1,v)
    rsb,fsb=report('T8.B',WB,yB,v=v,expected=(3,127200),show=True)
    glue=lambda f:rename_family(f,NEW)
    alpha=lambda f:expand_family(glue(f),v)
    nq=check_map(fs,fs1,glue)
    nq1=check_map(fs1,fsb,lambda f:expand_family(f,v))
    nq2=check_map(fs,fsb,alpha)
    assert nq == nq1 == nq2
    # Order checks need only the 424-state core: E is a fixed product factor.
    rsk=realizations(*map(canon,pair_from_classes(core)))
    fsk=families(rsk)
    rskb=realizations(*split_pair(*pair_from_classes(core),v))
    fskb=families(rskb)
    check_map(fsk,fskb,lambda f:expand_family(f,v),True)
    print(json.dumps(dict(name='T8.maps',families_checked=len(fs),quotient=nq,
                          core_cover_states=len(fsk),separated=separated(rs1,fs1,W1,v))),flush=True)
    # Direct admissible* checks for X={uuu,g}.
    X={(u,u,u),(u,u,u,v)}
    for h in X:
        assert expand_family((h,),v) not in fs
        for r in rs:
            for c in r:
                if not Counter(h)-Counter(c):
                    assert c in X and (c==h or h==(u,u,u))
            if h in r:
                rr=list(r);rr.remove(h)
                assert all(c.count(u)<=1 for c in rr)
    # No units are needed: alpha after expansion is the memberwise renaming.
    assert groups(rsb) == {canon(NEW.get(x,x) for x in h) for h in groups(rs)-X}
    print(json.dumps(dict(name='T8.admissible_star',valid=True,units=0,
                          also_N_star=True,non_simple_image=alpha(((u,u,u,v),)))),flush=True)

def t7_more():
    v,p,q=1009,20011,300007
    g=(u,u,u,v)
    r=canon(E+(g,(p,p),(p,p,q)))
    W,y=pair_from_classes(r)
    rs=realizations(canon(W),canon(y));fs=families(rs)
    partner=canon(((p,p),(p,p,q)))
    lp=below_class(g);lt=families((partner,))
    def local(f):
        return rename_family(expand_family(f,v),{u:p,v:q})
    assert all(packs(f,h)==packs(local(f),local(h)) for f in lp for h in lp)
    assert {local(f) for f in lp} == lt
    for label,d in [('only_E',NEW),('exAQ',{38:3803,40:4019,43:4337,70:7043,76:7607,
                  77:7741,114:11411,118:11813,119:11927,155:15511,
                  u:11617,v:100913,p:2001101,q:30000703})]:
        nr=rename_family(r,d)
        wn,yn=pair_from_classes(nr)
        rns,fns=report('T7.A1.'+label,wn,yn,u=d.get(u,u),v=d.get(v,v),expected=(1,14700),show=False)
        nq=check_map(fs,fns,lambda f:rename_family(f,d))
        sep=separated(rns,fns,wn,d.get(v,v),d.get(u,u))
        assert all(sep[k] for k in ('C1','C2','C3'))
        print(json.dumps(dict(name='T7.gluing.'+label,quotient=nq,separated=sep)),flush=True)
    print(json.dumps(dict(name='T7.local_order',ordered_pairs=len(lp)**2,valid=True)),flush=True)

def t7():
    v,p,q = 1009,20011,300007
    g = (u,u,u,v)
    partner = ((p,p),(p,p,q))
    r0 = canon(E+(g,))
    W0,y0 = pair_from_classes(r0)
    report('T7.A0', W0,y0,v=v,expected=(1,2100))
    report('T7.A0split', *split_pair(W0,y0,v),v=v,expected=None)
    W,y = pair_from_classes(r0+partner)
    rs,fs = report('T7.A',W,y,v=v,expected=(1,14700))
    report('T7.C1',*split_pair(W,y,v),v=v)
    local = below_class(g)
    target = families((partner,))
    rename = {u:p,v:q}
    def expand(f):
        out=[]
        for h in f:
            if h == (u,u,u): out.extend(((p,p),(p,p)))
            elif h == g: out.extend(partner)
            else: out.append(canon(rename[x] for x in h))
        return canon(out)
    local_map = {f:expand(f) for f in local}
    assert set(local_map.values()) == target
    inverse = {h:f for f,h in local_map.items()}
    def swap(f):
        left = canon(h for h in f if all(x in (u,v) for x in h))
        right = canon(h for h in f if all(x in (p,q) for x in h))
        middle = tuple(h for h in f if h not in left and h not in right)
        return canon(middle+local_map[left]+inverse[right])
    image,nq = check_fibres(fs,swap)
    assert image == fs
    assert all(swap(swap(f)) == f for f in fs)
    print(json.dumps(dict(name='T7.swap',all_families=len(fs),quotient=nq,local_states=len(local))),flush=True)

def t8():
    v=10007
    w=2*v-u
    core = canon(((u,u,u,v),(u,v,w),(u,w),(v,v),(v,v,v)))
    Wk,yk=pair_from_classes(core)
    report('T8.core',Wk,yk,v=v,expected=(3,424))
    report('T8.coreSplit',*split_pair(Wk,yk,v),v=v,expected=(3,424))
    W,y=pair_from_classes(canon(E+core))
    report('T8.A',W,y,v=v,expected=(3,127200))
    report('T8.C1',*split_pair(W,y,v),v=v,expected=(9,394368))

if __name__ == '__main__':
    globals()[sys.argv[1]]()
    print(json.dumps(dict(elapsed_seconds=round(time.monotonic()-START,3))),flush=True)
