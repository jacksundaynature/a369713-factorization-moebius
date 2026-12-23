"""Independent fixed-example checks for Section 33, from multiset definitions."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json


def contains(a, b):
    return not (Counter(b) - Counter(a))


def minus(a, b):
    assert contains(a, b)
    return tuple(sorted((Counter(a) - Counter(b)).elements()))


def overlap(a, b):
    return sum((Counter(a) & Counter(b)).values()) >= 2


@lru_cache(None)
def partitions(w):
    if not w:
        return ((),)
    result = set()
    for p in partitions(w[:-1]):
        result.add(tuple(sorted(p + ((w[-1],),))))
        for i in range(len(p)):
            q = p[:i] + p[i + 1:] + (tuple(sorted(p[i] + (w[-1],))),)
            result.add(tuple(sorted(q)))
    return tuple(sorted(result))


@lru_cache(None)
def below(bins):
    choices = [set(tuple(g for g in p if len(g) >= 2)
                   for p in partitions(b)) for b in bins]
    return frozenset(tuple(sorted(g for f in fs for g in f))
                     for fs in product(*choices))


def content(f):
    return tuple(sorted(x for g in f for x in g))


def restriction(f, u):
    return tuple(g for g in f if any(contains(e, g) for e in u))


class System:
    def __init__(self, w, y):
        self.w, self.y = tuple(sorted(w)), tuple(sorted(y))
        self.real = frozenset(p for p in partitions(self.w)
                              if tuple(sorted(map(sum, p))) == self.y)
        assert self.real and all(len(g) >= 2 for r in self.real for g in r)
        self.d = frozenset(f for r in self.real for f in below(r))
        self.m = frozenset(g for f in self.d for g in f)
        assert all(sum(g) not in self.w for g in self.m)
        self.order = {(f, h): f in below(h) for f in self.d for h in self.d}

    def key(self, f):
        return content(f), tuple(sorted(map(sum, f)))

    def u1(self, u):
        for r in self.real:
            if contains(r, u):
                if any(overlap(c, e) for c in minus(r, u) for e in u):
                    return False
            elif any(overlap(c, e) for c in r for e in u):
                return False
        return True

    def u2(self, u):
        fibers = defaultdict(list)
        for f in self.d - self.real:
            fibers[self.key(f)].append(restriction(f, u))
        return all(a == b or (a in ((), u) and b in ((), u))
                   for fs in fibers.values() for a in fs for b in fs)


def check_map(a, b, fn):
    images = {f: fn(f) for f in a.d}
    assert set(images.values()) == b.d and len(images) == len(b.d)
    assert {images[r] for r in a.real} == b.real
    for f in a.d:
        for h in a.d:
            assert a.order[f, h] == b.order[images[f], images[h]]
            assert (a.key(f) == a.key(h)) == (b.key(images[f]) == b.key(images[h]))
    return len(a.d) ** 2


def expansion(g):
    c = Counter(g)
    apex = max(c, key=c.get)
    rest = tuple(x for x in g if x != apex)
    if len(g) == 3 and c[apex] >= 2:
        other = rest[0] if rest else apex
        return tuple(sorted(((apex, apex), tuple(sorted((apex, other))))))
    if len(g) == 4 and c[apex] >= 3:
        other = rest[0] if rest else apex
        return tuple(sorted(((apex, apex), tuple(sorted((apex, apex, other))))))
    raise AssertionError(g)


def rewrite(f, x):
    return tuple(sorted(g for m in f for g in (expansion(m) if m in x else (m,))))


def admissible(a, x):
    for g in x:
        eps = expansion(g)
        u = Counter(g).most_common(1)[0][0]
        assert eps not in a.d
        for r in a.real:
            if g in r:
                for c in minus(r, (g,)):
                    assert c.count(u) <= 1
                    if len(g) == 3 and len(set(g)) == 2:
                        assert not overlap(c, g)
            for c in r:
                if contains(c, g):
                    assert c in x
                    assert c == g or (g == (u,) * 3 and len(c) == 4 and c.count(u) == 3)
        if len(g) == 4 and len(set(g)) == 2:
            assert (u,) * 3 in x


def check_nstar(a, b, fn):
    x = frozenset(g for g in a.m if len(fn((g,))) != 1)
    inv = {fn(f): f for f in a.d}
    xp = frozenset(g for g in b.m if len(inv[(g,)]) != 1)
    admissible(a, x)
    admissible(b, xp)
    psi = {g: fn((g,))[0] for g in a.m - x}
    assert set(psi.values()) == b.m - xp and len(psi) == len(b.m - xp)
    for f in a.d:
        assert tuple(sorted(psi[g] for g in rewrite(f, x))) == rewrite(fn(f), xp)
    # Enumerate all lists that could satisfy either containment in condition (a).
    bound = max(max(map(len, psi)), max(map(len, psi.values()))) // 2
    lists = [f for n in range(bound + 1)
             for f in combinations_with_replacement(sorted(psi), n)]
    for t in a.m - x:
        for f in lists:
            pf = tuple(sorted(psi[g] for g in f))
            assert contains(t, content(f)) == contains(psi[t], content(pf))
    return tuple(sorted(x)), tuple(sorted(xp))


def record(a, comparisons):
    return dict(realizations=len(a.real), groups=len(a.m), families=len(a.d),
                ordered_comparisons=comparisons)


out = {}
a = System((3, 12, 12, 15, 16, 16, 21, 22, 23), (24, 35, 38, 43))
u = ((3, 16, 16),)
v = ((12, 12), (15, 23))
assert a.u1(u) and a.u2(u) and a.u1(v) and a.u2(v)
local = {(): (), ((3, 16),): ((12, 12),), ((16, 16),): ((15, 23),), u: v}
inverse = {h: f for f, h in local.items()}


def swap(f):
    fu, fv = restriction(f, u), restriction(f, v)
    return tuple(sorted(minus(f, fu + fv) + local[fu] + inverse[fv]))


out['33.4'] = record(a, check_map(a, a, swap))
assert out['33.4']['families'] == 71 and len(a.m) == 13 and len(a.real) == 2

a = System((3, 3, 5, 5, 7), (10, 13))
keys = defaultdict(list)
for f in a.d:
    rank = sum(len(g) - 1 for g in f)
    key = (rank, sum(a.order[h, f] for h in a.d), sum(a.order[f, h] for h in a.d),
           sum(a.key(f) == a.key(h) for h in a.d), f in a.real)
    keys[key].append(f)
buckets = [tuple(sorted(v)) for v in keys.values()]
autos = []
for choices in product(*(permutations(b) for b in buckets)):
    mapping = {f: h for bucket, perm in zip(buckets, choices) for f, h in zip(bucket, perm)}
    if all(a.order[f, h] == a.order[mapping[f], mapping[h]] and
           (a.key(f) == a.key(h)) == (a.key(mapping[f]) == a.key(mapping[h]))
           for f in a.d for h in a.d):
        check_map(a, a, mapping.__getitem__)
        autos.append(check_nstar(a, a, mapping.__getitem__))
assert len(autos) == 4
expected = ((3, 3, 7), (3, 5, 5))
assert sum(x == expected and xp == expected for x, xp in autos) == 2
out['33.10'] = dict(**record(a, 4 * len(a.d) ** 2), automorphisms=4,
                    automorphisms_with_displayed_sets=2)

for name, w, y, wp, yp, expected_size in [
    ('33.16(1)', (1, 1, 1, 4), (7,), (1, 1, 1, 1, 4), (2, 6), 7),
    ('33.16(2)', (1, 1, 1, 1, 4, 4), (5, 7), (1, 1, 1, 1, 1, 4, 4), (2, 5, 6), 12),
]:
    a, b = System(w, y), System(wp, yp)
    x = frozenset(((1, 1, 1), (1, 1, 1, 4)))
    fn = lambda f: rewrite(f, x)
    comparisons = check_map(a, b, fn)
    assert check_nstar(a, b, fn) == (tuple(sorted(x)), ())
    assert len(a.d) == expected_size and len(a.real) == len(b.real) == 1
    out[name] = record(a, comparisons)

a = System((4, 7, 7, 10, 10, 24, 24, 27), (14, 44, 55))
u = ((10, 10, 24),)
f = tuple(sorted(((4, 10), (7, 24), (7, 27))))
h = tuple(sorted(((4, 27), (7, 7), (10, 24))))
assert a.u1(u) and not a.u2(u)
assert f in a.d - a.real and h in a.d - a.real and a.key(f) == a.key(h)
assert restriction(f, u) == () and restriction(h, u) == ((10, 24),)
assert (len(a.real), len(a.m), len(a.d)) == (2, 16, 79)
out['33.19'] = dict(**record(a, 0), u1=True, u2=False, witness_verified=True)

result = json.dumps(out, indent=2)
Path(__file__).with_name('check_results.json').write_text(result + '\n')
print(result)
