"""Independent finite checks for REQ-383; no author modules imported."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import json


def canon(items):
    return tuple(sorted(items))


def subtract(a, b):
    ca, cb = Counter(a), Counter(b)
    assert not cb - ca
    return canon((ca - cb).elements())


@lru_cache(None)
def submultisets(a):
    counts = sorted(Counter(a).items())
    return tuple(tuple(v for (v, _), n in zip(counts, ns) for _ in range(n))
                 for ns in product(*(range(n + 1) for _, n in counts)))


def realizations(W, targets):
    @lru_cache(None)
    def rec(left, ys):
        if not ys:
            return frozenset({()}) if not left else frozenset()
        answer = set()
        for block in submultisets(left):
            if block and sum(block) == ys[0]:
                for tail in rec(subtract(left, block), ys[1:]):
                    answer.add(canon((block,) + tail))
        return frozenset(answer)
    return rec(canon(W), canon(targets))


@lru_cache(None)
def partitions(block):
    if not block:
        return frozenset({()})
    answer = set()
    for part in submultisets(block):
        if part and part[0] == block[0]:
            for tail in partitions(subtract(block, part)):
                answer.add(canon((part,) + tail))
    return frozenset(answer)


def down(realization):
    answer = set()
    for choices in product(*(partitions(block) for block in realization)):
        answer.add(canon(block for choice in choices for block in choice
                         if len(block) >= 2))
    return answer


def lower_covers(family):
    result = set()
    for i, block in enumerate(family):
        rest = family[:i] + family[i + 1:]
        for first in submultisets(block):
            if not first or len(first) == len(block):
                continue
            second = subtract(block, first)
            result.add(canon(rest + tuple(b for b in (first, second)
                                         if len(b) >= 2)))
    return result


def value(W, family):
    return canon(subtract(W, sum(family, ())) + tuple(map(sum, family)))


def build(W, y):
    R = realizations(W, y)
    D = set().union(*(down(r) for r in R))
    groups = {g for f in D for g in f}
    assert all(sum(g) not in W for g in groups)
    assert not set(W) & set(y)
    return R, D


u, v, x, y = 1000, 10000, 100000, 1000000
core_W = (101, 103, 107, 109, 113, 127)
core_y = (317, 343)
WA = canon(core_W + (u, u, u, v, x, x, x, x, y))
yA = canon(core_y + (3*u + v, 4*x + y))
WB = canon(core_W + (u, u, u, u, v, x, x, x, x, x, y))
yB = canon(core_y + (2*u, 2*u + v, 2*x, 3*x + y))
RA, DA = build(WA, yA)
RB, DB = build(WB, yB)
assert len(RA) == len(RB) == 2
assert all(len(r) == 4 for r in RA)
assert all(len(r) == 6 for r in RB)
g, h = (u, u, u, v), (x, x, x, x, y)
assert all(g in r and h in r for r in RA)
assert all(not any(len(c) == 2 for c in r) for r in RA)
assert all(all(len(c) != 2 or c in ((u, u), (x, x)) for c in r) for r in RB)


def named_family(words, a=x, b=y):
    return canon(canon(a if c == 'a' else b for c in word)
                 for word in words.split())


# P5 rule R2 on the five-element block; its action is verified below.
h_rows = [('', ''), ('aa', 'aa'), ('ab', 'ab'), ('aaa', 'aa aa'),
          ('aab', 'aab'), ('aa aa', 'aaa'), ('aa ab', 'aa ab'),
          ('aaa ab', 'aa aa ab'), ('aa aab', 'aaab'),
          ('aaab', 'aa aab'), ('aaaa', 'aa aaa'), ('aaaab', 'aa aaab')]
h_map = {named_family(a): named_family(b) for a, b in h_rows}
assert set(h_map) == down((h,))
assert set(h_map.values()) == down(((x, x), (x, x, x, y)))


def alpha(family):
    h_part = canon(c for c in family if set(c) <= {x, y})
    result = list(h_map[h_part])
    for block in family:
        if block in h_part:
            continue
        if block == (u, u, u):
            result.extend(((u, u), (u, u)))
        elif block == g:
            result.extend(((u, u), (u, u, v)))
        else:
            result.append(block)
    return canon(result)


image = {f: alpha(f) for f in DA}
assert len(set(image.values())) == len(DA)
assert set(image.values()) == DB
assert {image[r] for r in RA} == set(RB)
incidences = 0
source_to_target, target_to_source = {}, {}
for f in DA:
    target = image[f]
    covers = lower_covers(f)
    incidences += len(covers)
    assert {image[e] for e in covers} == lower_covers(target)
    va, vb = value(WA, f), value(WB, target)
    assert source_to_target.setdefault(va, vb) == vb
    assert target_to_source.setdefault(vb, va) == va


def check_unit(D, R, unit, equivalence_key=None):
    def inside(block, member):
        return not Counter(block) - Counter(member)
    def overlap(a, b):
        return sum((Counter(a) & Counter(b)).values()) >= 2
    def restrict(f):
        return canon(c for c in f if any(inside(c, e) for e in unit))
    for r in R:
        if all(r.count(c) >= unit.count(c) for c in unit):
            rest = list(r)
            for c in unit:
                rest.remove(c)
            assert not any(overlap(c, e) for c in rest for e in unit)
        else:
            assert not any(overlap(c, e) for c in r for e in unit)
    restrictions = defaultdict(set)
    W = canon(c for block in next(iter(R)) for c in block)
    for f in D - set(R):
        key = value(W, f) if equivalence_key is None else equivalence_key[f]
        restrictions[key].add(restrict(f))
    for options in restrictions.values():
        assert len(options) == 1 or options <= {(), unit}


check_unit(DA, RA, (h,))
check_unit(DB, RB, ((x, x), (x, x, x, y)))

# Verify the actual rewritten-system conditions for the specified move (R).
Xset = {(u, u, u), g}
def contains(a, b):
    return not Counter(b) - Counter(a)

def expand(f):
    answer = []
    for c in f:
        if c == (u, u, u):
            answer.extend(((u, u), (u, u)))
        elif c == g:
            answer.extend(((u, u), (u, u, v)))
        else:
            answer.append(c)
    return canon(answer)

for c in Xset:
    assert expand((c,)) not in DA
    for r in RA:
        if c in r:
            rest = list(r)
            rest.remove(c)
            assert all(b.count(u) <= 1 for b in rest)
        for b in r:
            if contains(b, c):
                assert b in Xset and (b == c or c == (u, u, u) and b == g)
rewritten_to_original = {expand(f): f for f in DA}
assert len(rewritten_to_original) == len(DA)
DH = set(rewritten_to_original)
RH = {expand(r) for r in RA}
keyH = {f: value(WA, original) for f, original in rewritten_to_original.items()}
check_unit(DH, RH, (h,), keyH)
coreH = {b for f in DH for b in f if not contains(h, b)}
coreB = {b for f in DB for b in f
         if not any(contains(c, b) for c in ((x, x), (x, x, x, y)))}
assert coreH == coreB  # The kernel bijection is the identity, so (a) is automatic.

# Complete finite matching check for the stated exCA side B.
CA1 = ['pp', 'ppq', 'Xab', 'Xcd', 'Xef', 'Xgh', 'Xijk']
CA0 = ['XX', 'XXXp', 'pqa', 'pkc', 'pbe', 'idg', 'jfh']
disjoint_matchings = sum(all(not set(CA1[i]) & set(CA0[p[i]])
                             for i in range(7))
                         for p in permutations(range(7)))
assert disjoint_matchings == 0

# Each exCB prescribed pair with positive distinct letter values and sum(K)=X
# has five distinct exchanges in addition to its two prescribed realizations.
CB1 = canon(map(canon, ['pp', 'ppq', 'Xab', 'Xzc', 'Xeg', 'Xfn', 'Xmr', 'Yhis']))
CB0 = canon(map(canon, ['XXXXY', 'pqz', 'pae', 'pbf', 'pch', 'gmi', 'nrs', 'X']))
assert canon(sum(CB1, ())) == canon(sum(CB0, ()))
for Kword in ['pp', 'ppq', 'Yhis']:
    K = canon(Kword)
    variants = {CB1, CB0}
    for C in CB1:
        if 'X' in C:
            new_block = canon(subtract(C, ('X',)) + K)
            rest = list(CB1)
            rest.remove(C)
            rest.remove(K)
            variants.add(canon(rest + [new_block, ('X',)]))
    assert len(variants) == 7
    assert all(canon(sum(r, ())) == canon(sum(CB1, ())) for r in variants)

# Seven-state exceptional component used in ANS-381 Step 1.
K = ((1, 1), (1, 1, 2))
DK = down(K)
atoms = [((1, 1),), ((1, 2),)]
rank_two = [f for f in DK if sum(len(c)-1 for c in f) == 2]
atom_upper_counts = [sum(a in lower_covers(f) for f in rank_two) for a in atoms]
assert len(DK) == 7 and atom_upper_counts == [3, 2]

print(json.dumps({
    'counterexample': {'WA': WA, 'yA': yA, 'WB': WB, 'yB': yB,
                       'RA': sorted(RA), 'RB': sorted(RB),
                       'sizes': [len(WA), len(WB)],
                       'classes_per_realization': [4, 6],
                       'families_each': len(DA),
                       'interval_elements_each': len(source_to_target),
                       'cover_incidences_checked': incidences,
                       'units_U1_U2': True,
                       'R_admissible_rewritten_units_identity_kernel': True,
                       'diagram_map_bijective_covers_equivalence': True},
    'CA_disjoint_matchings_among_5040': disjoint_matchings,
    'CB_realization_lower_bound_for_prescribed_candidates': 7,
    'special_component': {'size': len(DK), 'atom_rank2_upper_counts': atom_upper_counts}
}, indent=2))
