"""Independent bounded checks for REQ-391; all definitions use exact integers."""
import hashlib
import itertools
import json
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path

START = time.monotonic()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

def group(xs):
    return tuple(sorted(xs))

def family(gs):
    return tuple(sorted(group(g) for g in gs))

def sub(a, b):
    c = Counter(b)
    c.subtract(a)
    return all(v >= 0 for v in c.values())

def minus(a, b):
    c = Counter(a)
    c.subtract(b)
    assert all(v >= 0 for v in c.values())
    return tuple(sorted(c.elements()))

@lru_cache(None)
def groups(g):
    c = Counter(g)
    vals = sorted(c)
    return tuple(sorted(tuple(v for v, n in zip(vals, ns) for _ in range(n))
                        for ns in itertools.product(*(range(c[v]+1) for v in vals))
                        if sum(ns) >= 2))

@lru_cache(None)
def down_group(g):
    gs = groups(g)
    out = set()
    def rec(rest, first, acc):
        out.add(tuple(acc))
        for j in range(first, len(gs)):
            if sub(gs[j], rest):
                rec(minus(rest, gs[j]), j, acc+[gs[j]])
    rec(g, 0, [])
    return frozenset(out)

@lru_cache(None)
def down(f):
    out = {()}
    for g in f:
        out = {tuple(sorted(a+b)) for a in out for b in down_group(g)}
    return frozenset(out)

@lru_cache(None)
def le(f, h):
    if not f:
        return True
    g, rest = f[-1], f[:-1]
    for j, target in enumerate(h):
        if j and target == h[j-1]:
            continue
        if sub(g, target):
            rem = minus(target, g)
            nh = h[:j]+h[j+1:]+((rem,) if len(rem) >= 2 else ())
            if le(rest, tuple(sorted(nh))):
                return True
    return False

def reals(W, y):
    c = Counter(W)
    vals = tuple(sorted(c, reverse=True))
    cap = tuple(c[v] for v in vals)
    targets = tuple(sorted(y))
    suffix = [0]*(len(vals)+1)
    for j in range(len(vals)-1, -1, -1):
        suffix[j] = suffix[j+1]+vals[j]*cap[j]
    def candidates(target):
        out = []
        def rec(j, rem, acc):
            if rem == 0:
                out.append(tuple(acc)+(0,)*(len(vals)-j))
                return
            if j == len(vals) or rem > suffix[j]:
                return
            for n in range(min(cap[j], rem//vals[j])+1):
                rec(j+1, rem-n*vals[j], acc+[n])
        rec(0, target, [])
        return out
    cs = [candidates(t) for t in targets]
    out = set()
    def rec(j, remaining, acc):
        if j == len(targets):
            if not any(remaining):
                out.add(family(acc))
            return
        for ns in cs[j]:
            if all(n <= r for n, r in zip(ns, remaining)):
                g = tuple(v for v, n in zip(vals, ns) for _ in range(n))
                rec(j+1, tuple(r-n for r,n in zip(remaining, ns)), acc+[g])
    rec(0, cap, [])
    return out

def inspect_pair(rs, expected_sizes):
    rs = tuple(family(r) for r in rs)
    W = group(v for g in rs[0] for v in g)
    y = group(map(sum, rs[0]))
    assert all(group(v for g in r for v in g) == W for r in rs)
    assert all(group(map(sum, r)) == y for r in rs)
    assert reals(W, y) == set(rs)
    all_groups = set().union(*(set(groups(g)) for r in rs for g in r))
    assert not any(sum(g) in W for g in all_groups)
    assert not set(W) & set(y)
    sizes = []
    for r in rs:
        # Components connected by a shared group must be counted together.
        comps = []
        for g in r:
            hit = [c for c in comps if any(set(groups(g)) & set(groups(h)) for h in c)]
            for c in hit:
                comps.remove(c)
            comps.append(tuple([g]+[h for c in hit for h in c]))
        assert all(not set().union(*(set(groups(g)) for g in a)) &
                   set().union(*(set(groups(g)) for g in b))
                   for a,b in itertools.combinations(comps,2))
        size = 1
        for component in comps:
            size *= len(down(family(component)))
        sizes.append(size)
    assert sizes == expected_sizes
    return {'content': len(W), 'rank': len(W)-len(y), 'realizations': len(rs),
            'groups': len(all_groups), 'branch_sizes': sizes}

A = [
    [[96]*4+[48],[66,69,102],[69,184,257],[69,95,182],[88,225,301],[5,221,403],[113,116,136]],
    [[69]*3+[225],[48,96,221],[66,96,184],[5,96,136],[96,113,301],[95,116,403],[88,102,182,257]],
]
B = [
    [[198]*2,[198]*3+[324],[68,192,206],[5,192,250],[85,192,292],[97,170,192],[12,47,212],[56,152,176]],
    [[192]*2,[192]*2+[12],[47,198,324],[5,68,198],[56,198,212],[97,152,198],[85,176,198],[170,206,250,292]],
]

TABLE = {
    (): (),
    ((1,1),): ((1,1),),
    ((1,2),): ((1,2),),
    ((1,1,1),): ((1,1),(1,1)),
    ((1,1,2),): ((1,1,2),),
    ((1,1),(1,1)): ((1,1,1),),
    ((1,1),(1,2)): ((1,1),(1,2)),
    ((1,1,1),(1,2)): ((1,1),(1,1),(1,2)),
    ((1,1),(1,1,2)): ((1,1,1,2),),
    ((1,1,1,2),): ((1,1),(1,1,2)),
    ((1,1,1,1),): ((1,1),(1,1,1)),
    ((1,1,1,1,2),): ((1,1),(1,1,1,2)),
}
TABLE = {family(k):family(v) for k,v in TABLE.items()}
assert set(TABLE) == set(down(family([[1,1,1,1,2]])))
assert set(TABLE.values()) == set(down(family([[1,1],[1,1,1,2]])))
for k,l in itertools.product(TABLE, repeat=2):
    assert le(k,l) == le(TABLE[k],TABLE[l])
    added = family(k+((1,2),))
    if added in TABLE:
        assert TABLE[added] == family(TABLE[k]+((1,2),))

def local(f, a, b):
    enc = {a:1,b:2}
    dec = {1:a,2:b}
    canon = family([[enc[x] for x in g] for g in f])
    return family([[dec[x] for x in g] for g in TABLE[canon]])

def phi(f, slots):
    rest = list(f)
    out = []
    for a,b in slots:
        special = group([a]*4+[b])
        part = tuple(g for g in f if g.count(a) >= 2 and sub(g,special))
        for g in part:
            rest.remove(g)
        out.extend(local(part,a,b))
    return family(out+rest)

slots = [(1,2),(2,1)]
systems = [
    [family([[1]*4+[2],[2]*4+[1]])],
    [family([[1]*4+[2],[2,2,1]])],
    [family([[1]*4+[2],[2,2,3]])],
    [family([[1]*4+[2],[2]*4+[1]]),family([[1,1,2],[2,2,1]])],
]
model_counts = []
for rs in systems:
    domain = set().union(*(down(r) for r in rs))
    targets = [phi(r,slots) for r in rs]
    target_domain = set().union(*(down(r) for r in targets))
    images = {f:phi(f,slots) for f in domain}
    assert set(images.values()) == target_domain
    assert len(images) == len(target_domain)
    for k,l in itertools.product(domain, repeat=2):
        assert le(k,l) == le(images[k],images[l])
    model_counts.append(len(domain))

report = {'frozen_sha256':'ba6ab74306e3b32f7c61a17c1ea0c7cc9286d2b8e20aecff684de7147ad70203'  # the submitted text
         ,
          'local_map_states':len(TABLE), 'local_map_order_comparisons':len(TABLE)**2,
          'two_index_abstract_system_family_counts':model_counts,
          'example_38_4':{label:inspect_pair(rs,[187500,328125])
                          for label,rs in [('A',A),('B',B)]}}
for label, rs in [('A',A),('B',B)]:
    gs = [set().union(*(set(groups(group(g))) for g in r)) for r in rs]
    common = gs[0] & gs[1]
    assert len(common) == 1 and len(next(iter(common))) == 2
    assert not any(le(family([next(iter(common))]*2),family(r)) for r in rs)
    report['example_38_4'][label]['branch_intersection_families'] = 2
    report['example_38_4'][label]['families'] = 187500+328125-2

P = [[[101,103,113],[107,109,127]],[[101,107,109],[103,113,127]]]
smallA = [family(p+[[1000]*3+[10000],[100000]*4+[1000000]]) for p in P]
smallB = [family(p+[[1000]*2,[1000]*2+[10000],[100000]*2,[100000]*3+[1000000]]) for p in P]
report['example_38_8'] = {}
for label,rs in [('A',smallA),('B',smallB)]:
    stat = inspect_pair(rs,[2100,2100])
    fs = set().union(*(down(r) for r in rs))
    assert len(fs) == 3864
    def delta(f):
        c=Counter(sum(g) for g in f)
        c.subtract(x for g in f for x in g)
        return tuple(sorted((k,v) for k,v in c.items() if v))
    stat['families']=len(fs)
    stat['interval_elements']=len({delta(f) for f in fs})
    assert stat['interval_elements'] == 3612
    report['example_38_8'][label]=stat

report['elapsed_seconds']=round(time.monotonic()-START,3)
old386 = HERE.parent / 'ans386'
cover_logs = [json.loads((old386/f'covers_{i}.log').read_text().splitlines()[0])
              for i in range(5)]
assert all(r['all_lower_cover_sets_match'] for r in cover_logs)
assert sum(r['cover_incidences'] for r in cover_logs) == 4809374
assert sum(r['families'] for r in cover_logs) == 515623
for side in ['A','B']:
    eq = json.loads((old386/f'equivalence_{side}.log').read_text().splitlines()[0])
    assert eq['interval_elements'] == 515622
    assert len(eq['equivalence_collisions']) == 1
    assert eq['family_rank_counts']['16'] == 2
saved_models = json.loads((HERE.parent/'ans387/check_models.json').read_text())
assert saved_models['status'] == 'PASS'
assert saved_models['statistics']['systems'] == 666
assert saved_models['statistics']['cover_incidences'] == 247719
assert saved_models['statistics']['two_slot_systems'] == 21
assert saved_models['statistics']['full_target_clause'] == 613
saved_example = json.loads((HERE.parent/'ans387/check_example.json').read_text())
assert saved_example['status'] == 'PASS'
assert saved_example['kernel_groups'] == [60,60]
assert saved_example['original_families_compared'] == 515623
report['prior_logs_audited_not_rerun'] = {
    'ANS386_cover_incidences':4809374,
    'ANS386_families':515623,
    'ANS387_systems':666,
    'ANS387_cover_incidences':247719,
    'ANS387_full_example_family_comparison':515623,
}
report['elapsed_seconds']=round(time.monotonic()-START,3)
report['status']='PASS'
(HERE/'audit391.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
