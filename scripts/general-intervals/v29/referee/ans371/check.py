"""Independent finite checks for REQ-371; no author-module imports.

Multiset primitives and the packing-order implementation adapt the referee's
REQ-369 checker. Realizations are generated directly from the requested sums.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import signal
import time

signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
signal.alarm(58)
START = time.monotonic()


def canon(xs):
    return tuple(sorted(xs))


@lru_cache(None)
def contains(a, b):
    return not (Counter(b) - Counter(a))


def minus(a, b):
    assert contains(a, b), (a, b)
    return canon((Counter(a) - Counter(b)).elements())


@lru_cache(None)
def overlap(a, b):
    return sum((Counter(a) & Counter(b)).values()) >= 2


@lru_cache(None)
def submultisets(w):
    counts = sorted(Counter(w).items())
    return tuple(tuple(x for (x, _), n in zip(counts, ns) for _ in range(n))
                 for ns in product(*(range(n + 1) for _, n in counts)))


@lru_cache(None)
def realizations(w, y):
    if not y:
        return ((),) if not w else ()
    return tuple(sorted({canon((g,) + r)
                         for g in submultisets(w) if len(g) >= 2 and sum(g) == y[0]
                         for r in realizations(minus(w, g), y[1:])}))


@lru_cache(None)
def partitions(w):
    if not w:
        return ((),)
    result = set()
    for p in partitions(w[:-1]):
        result.add(canon(p + ((w[-1],),)))
        for i in range(len(p)):
            result.add(canon(p[:i] + p[i + 1:] + (canon(p[i] + (w[-1],)),)))
    return tuple(sorted(result))


@lru_cache(None)
def below(bins):
    choices = [set(tuple(g for g in p if len(g) >= 2) for p in partitions(b))
               for b in bins]
    return frozenset(canon(g for f in fs for g in f) for fs in product(*choices))


def content(f):
    return canon(x for g in f for x in g)


def restriction(f, u):
    return tuple(g for g in f if any(contains(e, g) for e in u))


class System:
    def __init__(self, w, y):
        self.w, self.y = canon(w), canon(y)
        self.real = frozenset(realizations(self.w, self.y))
        assert self.real
        self.d = frozenset(f for r in self.real for f in below(r))
        self.m = frozenset(g for f in self.d for g in f)
        assert all(sum(g) not in self.w for g in self.m)
        self.val = {f: (content(f), canon(map(sum, f))) for f in self.d}

    def u1(self, u):
        return (any(contains(r, u) for r in self.real) and
                all(not any(overlap(c, e) for c in (minus(r, u) if contains(r, u) else r)
                            for e in u) for r in self.real))

    def u2(self, u):
        fibers = defaultdict(set)
        for f in self.d - self.real:
            fibers[self.val[f]].add(restriction(f, u))
        return all(len(v) <= 1 or v <= {(), u} for v in fibers.values())

    def units(self):
        candidates = {u for r in self.real for u in submultisets(r) if u}
        return sorted(u for u in candidates if self.u1(u) and self.u2(u))


class Rewritten(System):
    def __init__(self, a, x):
        self.real = frozenset(rewrite(r, x) for r in a.real)
        self.d = frozenset(rewrite(f, x) for f in a.d)
        self.m = frozenset(g for f in self.d for g in f)
        self.val = {rewrite(f, x): a.val[f] for f in a.d}
        assert len(self.d) == len(a.d)


def expansion(g):
    counts = Counter(g)
    u = counts.most_common(1)[0][0]
    rest = tuple(x for x in g if x != u)
    assert (len(g) == 3 and counts[u] >= 2) or (len(g) == 4 and counts[u] >= 3)
    v = rest[0] if rest else u
    return canon(((u, u), canon((u,) * (len(g) - 2) + (v,))))


def rewrite(f, x):
    return canon(g for m in f for g in (expansion(m) if m in x else (m,)))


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


def check_map(a, b, mapping):
    assert set(mapping) == a.d
    assert len(set(mapping.values())) == len(a.d) and set(mapping.values()) == b.d
    assert {mapping[r] for r in a.real} == b.real
    for f in a.d:
        for h in a.d:
            assert (f in below(h)) == (mapping[f] in below(mapping[h]))
            assert (a.val[f] == a.val[h]) == (b.val[mapping[f]] == b.val[mapping[h]])
    return len(a.d) ** 2


def check_nstar(a, b, x, xp, psi):
    admissible(a, x)
    admissible(b, xp)
    assert set(psi) == a.m - x and set(psi.values()) == b.m - xp
    assert len(set(psi.values())) == len(psi)
    bound = max(max(map(len, psi)), max(map(len, psi.values()))) // 2
    for n in range(bound + 1):
        for f in combinations_with_replacement(sorted(psi), n):
            cf, pf = content(f), content(tuple(psi[g] for g in f))
            for t, pt in psi.items():
                assert contains(t, cf) == contains(pt, pf)
    inverse = {rewrite(f, xp): f for f in b.d}
    mapping = {f: inverse[canon(psi[g] for g in rewrite(f, x))] for f in a.d}
    comparisons = check_map(a, b, mapping)
    return mapping, comparisons


def sizes(a):
    return dict(realizations=len(a.real), groups=len(a.m), families=len(a.d))


def cancellation(s):
    """Test every common subfamily, not only the maximal common subfamily."""
    fibers = defaultdict(list)
    for f in s.d - s.real:
        fibers[s.val[f]].append(f)
    checked = 0
    for fs in fibers.values():
        for i, f in enumerate(fs):
            for h in fs[:i]:
                common = canon((Counter(f) & Counter(h)).elements())
                for r in submultisets(common):
                    checked += 1
                    ff, hh = minus(f, r), minus(h, r)
                    assert ff in s.d and hh in s.d
                    if s.val[ff] != s.val[hh]:
                        return dict(cancellative=False, witness=(f, h, r), checks=checked)
    return dict(cancellative=True, checks=checked)


def all_isos(a, b):
    """Joint color refinement and exhaustive relational backtracking."""
    aa, bb = sorted(a.d), sorted(b.d)
    if len(aa) != len(bb):
        return []
    n = len(aa)

    def relations(s, fs):
        return [[int(f in below(h)) + 2 * int(h in below(f)) +
                 4 * int(s.val[f] == s.val[h]) for h in fs] for f in fs]

    ra, rb = relations(a, aa), relations(b, bb)
    initial = [[(sum(len(g) - 1 for g in f), f in s.real) for f in fs]
               for s, fs in ((a, aa), (b, bb))]

    def label(sig):
        ids = {v: i for i, v in enumerate(sorted(set(sig[0] + sig[1])))}
        return [[ids[v] for v in row] for row in sig]

    colors = label(initial)
    while True:
        sig = [[(cs[i], tuple(sorted(Counter((r[i][j], cs[j]) for j in range(n)).items())))
                for i in range(n)] for cs, r in zip(colors, (ra, rb))]
        refined = label(sig)
        assert Counter(refined[0]) == Counter(refined[1])
        if len(set(refined[0])) == len(set(colors[0])):
            colors = refined
            break
        colors = refined
    candidates = [[j for j in range(n) if colors[0][i] == colors[1][j]] for i in range(n)]
    result, chosen, used = [], {}, set()

    def search():
        if len(chosen) == n:
            result.append({aa[i]: bb[j] for i, j in chosen.items()})
            return
        best_i, best_js = None, None
        for i in range(n):
            if i in chosen:
                continue
            js = [j for j in candidates[i] if j not in used and
                  all(ra[i][k] == rb[j][v] and ra[k][i] == rb[v][j]
                      for k, v in chosen.items())]
            if not js:
                return
            if best_js is None or len(js) < len(best_js):
                best_i, best_js = i, js
                if len(js) == 1:
                    break
        for j in best_js:
            chosen[best_i] = j
            used.add(j)
            search()
            used.remove(j)
            del chosen[best_i]

    search()
    return result


out = {}
a = System((2, 2, 2, 7, 7, 12), (16, 16))
x = frozenset(((2, 2, 12), (2, 7, 7)))
psi = {g: g for g in a.m - x}
psi[(2, 2)], psi[(2, 7)] = (2, 7), (2, 2)
mapping, comparisons = check_nstar(a, a, x, x, psi)
assert sizes(a) == dict(realizations=1, groups=6, families=16)
f, h = canon(((2, 12), (2, 7, 7))), canon(((2, 2, 12), (7, 7)))
assert a.val[f] == a.val[h] and f not in a.real and h not in a.real
assert not any(any(contains(c, (2, 2, 12)) for c in u) for u in a.units())
out['M.3'] = dict(**sizes(a), comparisons=comparisons, units=a.units(),
                  cancellation=cancellation(Rewritten(a, x)),
                  map={str(f): mapping[f] for f in sorted(a.d)})

# Counterexample to "g is a member of a unit" in Section 6.
a, b = System((1, 1, 1, 1), (4,)), System((1, 1, 1, 1, 1), (2, 3))
mapping = {(): (), ((1, 1),): ((1, 1),),
           ((1, 1, 1),): ((1, 1), (1, 1)),
           ((1, 1), (1, 1)): ((1, 1, 1),),
           ((1, 1, 1, 1),): ((1, 1), (1, 1, 1))}
assert len(a.units()) == len(b.units()) == 1
comparisons = check_map(a, b, mapping)
assert not any((1, 1, 1) in u for u in a.units())
bad = {g for g in a.m if len(mapping[(g,)]) != 1}
paired_units = [u for u in a.units() if mapping[u] in b.units()]
literal_n = {g for g in bad if not any(g in u for u in paired_units)}
assert literal_n == {(1, 1, 1)}
out['section6_counterexample'] = dict(A=sizes(a), B=sizes(b), comparisons=comparisons,
                                     units_A=a.units(), units_B=b.units(),
                                     canonical_X0=sorted(bad), literal_N=sorted(literal_n),
                                     R_expansion_X=[])

# Example M.6: find a suitable isomorphism independently from the full diagrams.
a = System((10, 36, 36, 49, 49, 49, 75, 75, 75, 88, 88, 88), (98, 124, 124, 147, 225))
b = System((51, 51, 51, 56, 56, 92, 92, 92, 97, 97, 133, 138, 138),
           (148, 148, 184, 194, 194, 276))
x = frozenset(((36, 36, 75), (49, 88, 88), (75, 75, 75)))
xp = frozenset(((51, 51, 92),))
isos = all_isos(a, b)
eligible = [m for m in isos if {g for g in a.m if len(m[(g,)]) != 1} == x
            and {g for g in b.m if len({v: k for k, v in m.items()}[(g,)]) != 1} == xp]
assert eligible
mapping = eligible[0]
psi = {g: mapping[(g,)][0] for g in a.m - x}
verified, comparisons = check_nstar(a, b, x, xp, psi)
assert verified == mapping
h = (75, 75, 75)
y = x - {h}
admissible(a, y)
sa, sb = Rewritten(a, y), Rewritten(b, xp)
u, v = (h,), ((56, 138), (56, 138))
assert mapping[u] == v
assert sa.u1(u) and sa.u2(u) and sb.u1(v) and sb.u2(v)
assert a.u1(u) and a.u2(u) and b.u1(v) and b.u2(v)
local = {p: rewrite(mapping[p], xp) for p in below(u)}
ker = {g: mapping[(g,)][0] for g in sa.m if not any(contains(c, g) for c in u)}
assert set(ker.values()) == {g for g in sb.m if not any(contains(c, g) for c in v)}
for f in a.d:
    k = rewrite(f, y)
    ku = restriction(k, u)
    actual = canon(tuple(ker[g] for g in minus(k, ku)) + local[ku])
    assert actual == rewrite(mapping[f], xp)
assert sorted(int(h in r) for r in a.real) == [0, 1, 1]
units = a.units()
good_units = [q for q in units if mapping[q] in b.units()]
n = {g for g in x if not any(g in q for q in good_units)}
np = {g for g in xp if not any(g in mapping[q] for q in good_units)}
assert n == y and np == xp
out['M.6'] = dict(A=sizes(a), B=sizes(b), comparisons=comparisons,
                 cancellation_A=cancellation(Rewritten(a, x)),
                 cancellation_B=cancellation(Rewritten(b, xp)),
                 all_isomorphisms=len(isos), eligible_isomorphisms=len(eligible),
                 psi={str(g): v for g, v in sorted(psi.items())},
                 realizations=[dict(R=r, Rp=mapping[r], delta=int(h in r),
                                    intrinsic=sum(g in r for g in n)-sum(g in mapping[r] for g in np))
                               for r in sorted(a.real)],
                 source_units=units, target_units=b.units(),
                 rewritten_unit_u=u, rewritten_unit_v=v,
                 R_formula_checked_families=len(a.d))

out['elapsed_seconds'] = round(time.monotonic() - START, 3)
Path(__file__).with_name('check_results.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps(out, indent=2))
