"""Independent exact finite packing checks, with no author imports."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
import random
import time

C = lambda xs: tuple(sorted(xs))

@lru_cache(None)
def partitions(g):
    if not g:
        return ((),)
    a, rest = g[0], g[1:]
    out = set()
    for P in partitions(rest):
        out.add(C(P+((a,),)))
        for i,h in enumerate(P):
            out.add(C(P[:i]+P[i+1:]+(C(h+(a,)),)))
    return tuple(out)

@lru_cache(None)
def low1(g):
    return frozenset(C(h for h in P if len(h)>=2) for P in partitions(g))

def low(R):
    out = {()}
    for g in R:
        out = {C(f+h) for f in out for h in low1(g)}
    return out

@lru_cache(None)
def splits(g):
    counts = Counter(g)
    letters = sorted(counts)
    out = set()
    for ns in product(*(range(counts[a]+1) for a in letters)):
        h = tuple(a for a,n in zip(letters,ns) for _ in range(n))
        if not h or len(h)==len(g):
            continue
        j = C((counts-Counter(h)).elements())
        out.add(C(b for b in (h,j) if len(b)>=2))
    return tuple(out)

def covers(f):
    return {C(f[:i]+f[i+1:]+s) for i,g in enumerate(f) for s in splits(g)}

def F(*words):
    return C(C(w) for w in words)

base = [(F(),F()), (F('xx'),F('xx')), (F('xxx'),F('xx','xx')),
        (F('xxy'),F('xxy')), (F('xx','xx'),F('xxx')),
        (F('xx','xxy'),F('xxxy')), (F('xxxy'),F('xx','xxy')),
        (F('xxxx'),F('xx','xxx')), (F('xxxxy'),F('xx','xxxy'))]

def tables(slots):
    out = []
    for u,v in slots:
        rho = {'x':u,'y':v}
        rename = lambda f: C(C(rho[a] for a in g) for g in f)
        out.append({rename(f):rename(h) for f,h in base})
    return out

def sub(g,h):
    return not (Counter(g)-Counter(h))

def phi(f,slots,ts):
    used = []
    out = []
    for (u,v),tab in zip(slots,ts):
        G = C(u*4+v)
        local = C(g for g in f if g.count(u)>=2 and sub(g,G))
        if local not in tab:
            return None
        out.extend(tab[local])
        used.extend(local)
    assert len(used) == len(f) - len(list((Counter(f)-Counter(used)).elements()))
    out.extend((Counter(f)-Counter(used)).elements())
    return C(out)

def source_conditions(Rs,slots):
    for u,v in slots:
        G = C(u*4+v)
        for R in Rs:
            rest = list(R)
            if G in R:
                rest.remove(G)
                if any(g.count(u)>1 for g in rest):
                    return False
            elif any(g.count(u)>2 for g in R) or sum(g.count(u)==2 for g in R)>1:
                return False
    return True

def target_system(Rs,slots):
    out = []
    for R in Rs:
        new = list(R)
        for u,v in slots:
            G = C(u*4+v)
            if G in new:
                new.remove(G)
                new.extend([C(u*2),C(u*3+v)])
        out.append(C(new))
    return out

def target_conditions(Rs,slots):
    for R in Rs:
        for u,v in slots:
            H = [C(u*2),C(u*3+v)]
            if all(g in R for g in H):
                rest = list((Counter(R)-Counter(H)).elements())
                if any(g.count(u)>1 for g in rest):
                    return False
            elif any(g in R for g in H) or any(g.count(u)>2 for g in R) or sum(g.count(u)==2 for g in R)>1:
                return False
    return True

stats = Counter()

def check(Rs,slots,cap=350):
    ts = tables(slots)
    targets = target_system(Rs,slots)
    D = set().union(*(low(R) for R in Rs))
    if len(D)>cap:
        stats['over_cap'] += 1
        return
    E = set().union(*(low(R) for R in targets))
    mapping = {f:phi(f,slots,ts) for f in D}
    assert None not in mapping.values(), Rs
    assert len(set(mapping.values())) == len(D) and set(mapping.values()) == E, Rs
    for f,h in mapping.items():
        cs = covers(f)
        assert {mapping[g] for g in cs} == covers(h), (Rs,f)
        stats['cover_incidences'] += len(cs)
    assert [mapping[R] for R in Rs] == targets
    stats['systems'] += 1
    stats['families'] += len(D)
    stats['two_slot_systems' if len(slots)==2 else 'one_slot_systems'] += 1
    stats['full_target_clause' if target_conditions(targets,slots) else 'target_clause_fails'] += 1

start = time.monotonic()
# Local twelve-state table: restore the shared atom and verify all covers.
local_source, local_target = low(F('xxxxy')),low(F('xx','xxxy'))
tab = tables([('x','y')])
local_map = {f:phi(f,[('x','y')],tab) for f in local_source}
assert len(local_source)==len(local_target)==12
assert set(local_map.values())==local_target
for f,h in local_map.items():
    assert {local_map[g] for g in covers(f)} == covers(h)

# Reciprocal apexes, with a shared atom xy, and all possible active masks.
slots = [('x','y'),('y','x')]
candidates = [F('xxxxy','yyyyx'), F('xxxxy','yya'), F('yyyyx','xxa'),
              F('xxy','xyy'), F('xxa','yya'), F('xya')]
for count in (2,3):
    for Rs in combinations(candidates,count):
        assert source_conditions(Rs,slots)
        if all(any(C(u*4+v) in R for R in Rs) for u,v in slots):
            check(Rs,slots,cap=1000)

# Two disjoint apex pairs, including both-present and neither-present branches.
slots = [('x','y'),('a','b')]
for Rs in [[F('xxxxy','aaaab'),F('xxy','aab')],
           [F('xxxxy','aab'),F('aaaab','xxy'),F('xya','aby')]]:
    assert source_conditions(Rs,slots)
    check(Rs,slots,cap=1000)

# Fixed-seed source-L1/L2 models. Every accepted system is checked exactly.
rng = random.Random(387)
words = [C(w) for n in range(2,5) for w in combinations_with_replacement('xya',n)]
words = [w for w in words if w.count('x')<=2]
small_x = [w for w in words if w.count('x')<=1]
G = C('xxxxy')
for trial in range(800):
    if time.monotonic()-start>45:
        stats['time_limit_reached'] += 1
        break
    Rs = [C([G]+rng.choices(small_x,k=rng.randrange(3)))]
    for _ in range(rng.randint(1,2)):
        Rs.append(C(rng.choices(words,k=rng.randint(1,3))))
    if not source_conditions(Rs,[('x','y')]):
        stats['source_condition_rejects'] += 1
        continue
    check(Rs,[('x','y')])

# A tiny exact example explaining a limitation of the negative controls.
control = [F('xxxxy'),F('xxx')]
targets = target_system(control,[('x','y')])
D = set().union(*(low(R) for R in control))
E = set().union(*(low(R) for R in targets))
mapping = {f:phi(f,[('x','y')],tab) for f in D}
assert len(D)==len(E)==12 and set(mapping.values())==E
assert all({mapping[g] for g in covers(f)} == covers(h) for f,h in mapping.items())
assert mapping[control[1]] != targets[1]

# Why Definition Y.2 must explicitly require the a_j to be order isomorphisms.
# The numerical pair is W={1,3,9}, y={13}, with its whole realization a unit.
unit_branch = low(F('abc'))
bad_unit_map = {f:f for f in unit_branch}
bad_unit_map[()] = F('ab')
bad_unit_map[F('ab')] = ()
values = {'a':1,'b':3,'c':9}
def numerical_value(f):
    remaining = Counter('abc')
    sums = []
    for g in f:
        remaining.subtract(g)
        sums.append(sum(values[a] for a in g))
    return C(sums+[values[a] for a in remaining.elements()])
assert len(unit_branch)==5
assert len({numerical_value(f) for f in unit_branch})==5
assert len(set(bad_unit_map.values()))==5 and bad_unit_map[F('abc')]==F('abc')
assert covers(bad_unit_map[()]) != set()

print(json.dumps(dict(status='PASS',statistics=dict(stats),
    local_table_states=12,negative_control_union_isomorphic=True,
    negative_control_prescribed_realizations_not_mapped=True,
    missing_unit_map_hypothesis_counterexample=True,
    elapsed_seconds=round(time.monotonic()-start,3)),indent=2))
