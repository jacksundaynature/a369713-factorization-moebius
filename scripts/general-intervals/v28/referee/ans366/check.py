"""Independent finite checks for the shared-expansion deletion argument."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def submultiset(a, b):
    return not (Counter(a) - Counter(b))


def subgroups(g):
    return sorted({tuple(g[i] for i in ix)
                   for n in range(2, len(g) + 1)
                   for ix in combinations(range(len(g)), n)})


def partitions(values):
    if not values:
        yield ()
        return
    first, rest = values[0], values[1:]
    for tail in partitions(rest):
        yield ((first,),) + tail
        for i, block in enumerate(tail):
            yield tail[:i] + ((first,) + block,) + tail[i + 1:]


def signature(w, family):
    unused = Counter(w)
    for group in family:
        unused.subtract(group)
    assert all(n >= 0 for n in unused.values())
    return tuple(sorted(list(unused.elements()) + [sum(g) for g in family]))


def expansion(g):
    counts = Counter(g)
    apex = next(v for v, n in counts.items() if n >= 2)
    rest = list(g)
    rest.remove(apex)
    rest.remove(apex)
    return tuple(sorted(((apex, apex), tuple(sorted((apex, rest[0]))))))


w = (7, 10, 10, 11, 13, 17)
y = (31, 37)
realizations = sorted({tuple(sorted(tuple(sorted(g)) for g in p))
                       for p in partitions(w)
                       if tuple(sorted(map(sum, p))) == y})
assert len(realizations) == 2
groups = sorted({h for r in realizations for g in r for h in subgroups(g)})
assert all(sum(g) not in w for g in groups)
assert all(len(g) >= 2 for r in realizations for g in r)
assert all(any(sum(g) == s and len(g) >= 2
               for r in realizations for g in r) for s in y)
xset = ((10, 10, 11), (10, 10, 17))
families = set()
for r in realizations:
    branch = {()}
    for g in r:
        branch = {tuple(sorted(f + addition))
                  for f in branch for addition in [()] + [(h,) for h in subgroups(g)]}
    families.update(branch)

for g in xset:
    apex = next(v for v, n in Counter(g).items() if n >= 2)
    for r in realizations:
        if g in r:
            others = list(r)
            others.remove(g)
            assert all(Counter(h)[apex] <= 1 for h in others)
            assert all(sum((Counter(g) & Counter(h)).values()) <= 1 for h in others)
        for h in r:
            if submultiset(g, h):
                assert h == g
    assert expansion(g) not in families

k = (10, 10)
deleted = []
for g in xset:
    r = next(r for r in realizations if g in r)
    a = list(expansion(g))
    a.remove(k)
    f = list(r)
    f.remove(g)
    f += a
    f = tuple(sorted(f))
    assert f in families
    deleted.append({"g": g, "family": f, "signature": signature(w, f)})
assert deleted[0]["signature"] != deleted[1]["signature"]

# Check the local splitting obstruction independently over all bounded triples.
triples = list(combinations_with_replacement(range(1, 9), 3))
local_tests = 0
for g in triples:
    for h in triples:
        for a in set(combinations(g, 2)):
            for b in set(combinations(h, 2)):
                left = tuple(sorted(tuple((Counter(g) - Counter(a)).elements())
                                    + (sum(a), sum(h))))
                right = tuple(sorted(tuple((Counter(h) - Counter(b)).elements())
                                     + (sum(b), sum(g))))
                if left == right:
                    assert sum(g) == sum(h)
                local_tests += 1

result = {
    "example": {"W": w, "y": y, "realizations": realizations,
                "groups": len(groups), "families": len(families),
                "reduced_sum_free": True, "admissible_X": xset,
                "shared_expansion_member": k, "deleted_families": deleted},
    "local_split_tests": {"entries": "1..8", "triples": len(triples),
                          "ordered_cases": local_tests, "failures": 0},
}
Path(__file__).with_name("check_results.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
