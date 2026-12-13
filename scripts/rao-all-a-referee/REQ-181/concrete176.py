"""Independent integer implementation of NOTES 7.1, 7.2 and 7.8.

No author modules are read or imported. Elements use lexicographically
sorted (red, blue) blocks; relative blocks retain the parent's slot sets.
"""
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement


def element(blocks, flag):
    return tuple(sorted(blocks)), flag


def weight(x):
    return sum(r for r, c in x[0]) + 2 * x[1]


def rank(x):
    return 3 + sum(r for r, c in x[0]) + x[1] - len(x[0])


def valid(x, a):
    b, f = x
    return (f in (0, 1) and sum(c for r, c in b) == 3
            and all(r >= 0 and c > 0 and (r, c) != (0, 3) for r, c in b)
            and sum((r, c) == (1, 1) for r, c in b) <= 1 and weight(x) <= a)


def slots(x):
    if len(x[0]) == 2:
        return tuple(sorted(x[0], key=lambda rc: -rc[1]))
    return x[0]


def base(x):
    return tuple(((i,), 0) for i in range(len(x[0]))), x[1]


def concretize(x, rel):
    rs = slots(x)
    return element([(sum(rs[i][0] for i in t) + e,
                     sum(rs[i][1] for i in t)) for t, e in rel[0]], rel[1])


def moves_at(x, a, rel=None):
    if rel is None:
        rel = base(x)
    bs, flag = rel
    raw = []
    for i, (t, e) in enumerate(bs):
        for name, add, f in [('R', 1, flag)] + ([('A', 2, 0)] if flag else []):
            b = list(bs)
            b[i] = t, e + add
            raw.append(((name, i), (tuple(sorted(b)), f)))
    if not flag:
        raw.append((('F',), (bs, 1)))
    for i, j in combinations(range(len(bs)), 2):
        b = [be for k, be in enumerate(bs) if k not in (i, j)]
        b.append((tuple(sorted(bs[i][0] + bs[j][0])), bs[i][1] + bs[j][1]))
        raw.append((('M', i, j), (tuple(sorted(b)), flag)))
    seen = set()
    out = []
    for desc, z in raw:
        concrete = concretize(x, z)
        if valid(concrete, a) and concrete not in seen:
            seen.add(concrete)
            out.append((desc, z, concrete))
    return out


@lru_cache(maxsize=None)
def maps(source_blues, target_blues):
    """All labeled blue-preserving surjections; no red information used."""
    out = []
    n = len(target_blues)
    for assignment in product(range(n), repeat=len(source_blues)):
        if tuple(sum(c for i, c in enumerate(source_blues) if assignment[i] == j)
                 for j in range(n)) == target_blues:
            out.append(assignment)
    return tuple(out)


@lru_cache(maxsize=150000)
def leq(x, y):
    xb, xf = x
    yb, yf = y
    if len(xb) < len(yb):
        return False
    for assignment in maps(tuple(c for r, c in xb), tuple(c for r, c in yb)):
        spare = [r - sum(xb[i][0] for i, j0 in enumerate(assignment) if j0 == j)
                 for j, (r, c) in enumerate(yb)]
        if min(spare) >= 0 and (not xf or yf or max(spare) >= 2):
            return True
    return False


def lower_vectors(x, shape, target_flag):
    out = set()
    for assignment in maps(tuple(c for r, c in x[0]), shape):
        reds = tuple(sum(x[0][i][0] for i, dest in enumerate(assignment) if dest == j)
                     for j in range(len(shape)))
        if not x[1] or target_flag:
            out.add(reds)
        if x[1]:
            for j in range(len(shape)):
                out.add(tuple(r + 2 * (i == j) for i, r in enumerate(reds)))
    return out


def candidates(u, v, a):
    """The complete Lemma U family, with duplicate elements removed."""
    out = set()
    for shape in ((3,), (2, 1), (1, 1, 1)):
        if len(shape) > min(len(u[0]), len(v[0])):
            continue
        for flag in (0, 1):
            us, vs = lower_vectors(u, shape, flag), lower_vectors(v, shape, flag)
            for ru in us:
                for rv in vs:
                    lower = tuple(max(r, s) for r, s in zip(ru, rv))
                    if shape == (3,):
                        repaired = [(max(lower[0], 1),)]
                    elif shape == (1, 1, 1) and lower.count(1) > 1:
                        repaired = [tuple(2 if r == 1 and i != keep else r
                                          for i, r in enumerate(lower))
                                    for keep, r in enumerate(lower) if r == 1]
                    else:
                        repaired = [lower]
                    for rs in repaired:
                        z = element(zip(rs, shape), flag)
                        if valid(z, a):
                            out.add(z)
    return out


def type_of(x, a, cd=4, cs=6):
    r = [rc[0] for rc in slots(x)]
    s = a - weight(x)
    if len(r) == 3:
        g, h = r[1] - r[0], r[2] - r[1]
        ds, ss = r + [g, h, g + h], [s, g - s, h - s, g + h - s]
    else:
        ds, ss = r, [s]
    return len(r), x[1], tuple(max(-c, min(c, v)) for values, c in ((ds, cd), (ss, cs)) for v in values)


def near_top(x, a):
    return a - weight(x) + x[1] + len(x[0]) - 1 <= 2


def local_data(x, a, include_candidates=True):
    atoms = moves_at(x, a)
    covers = [moves_at(x, a, rel) for d, rel, z in atoms]
    p1 = tuple(d for d, rel, z in atoms)
    p2 = tuple(tuple(d for d, rel, z in row) for row in covers)
    p3 = tuple(tuple(tuple(leq(u, z) for d, rel, z in row) for row in covers)
               for d, rel, u in atoms)
    cand = {}
    p4 = []
    if include_candidates:
        for i, (_, _, u) in enumerate(atoms):
            for j, (_, _, v) in enumerate(atoms):
                if i == j:
                    continue
                pair = min(i, j), max(i, j)
                if pair not in cand:
                    cand[pair] = candidates(u, v, a)
                p4.append(tuple(sorted({tuple(leq(z, c) for d, rel, z in covers[j])
                                         for c in cand[pair]})))
    sig = ('near_top',) if near_top(x, a) else (p1, p2, p3, tuple(p4))
    return {'signature': sig, 'atoms': atoms, 'covers': covers, 'p3': p3, 'candidates': cand}


def transition(x, a, data=None):
    parent = type_of(x, a)
    if near_top(x, a):
        return parent, 'near_top'
    if data is None:
        data = local_data(x, a, False)
    out = []
    for j, (desc, rel, child) in enumerate(data['atoms']):
        own = {z: d for d, rel, z in moves_at(child, a)}
        row = data['covers'][j]
        assert len(own) == len(row)
        translation = tuple(own[z] for d, rel, z in row)
        out.append((desc, tuple(d for d, rel, z in row), type_of(child, a), translation))
    return parent, tuple(out)


def enumerate_elements(a):
    out = []
    for flag in (0, 1):
        for shape in ((3,), (2, 1), (1, 1, 1)):
            iterator = (combinations_with_replacement(range(a + 1), 3)
                        if len(shape) == 3 else product(range(a + 1), repeat=len(shape)))
            for rs in iterator:
                x = element(zip(rs, shape), flag)
                if valid(x, a):
                    out.append(x)
    return out
