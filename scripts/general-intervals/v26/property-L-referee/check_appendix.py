"""Independent finite checks from partitions and merges; no author code is imported."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def total(g):
    return tuple(map(sum, zip(*g)))


def subtract(a, b):
    c = Counter(a)
    c.subtract(b)
    assert all(v >= 0 for v in c.values())
    return tuple(sorted(c.elements()))


@lru_cache(None)
def partitions(w):
    if not w:
        return ((),)
    out = set()
    x, rest = w[0], w[1:]
    for p in partitions(rest):
        out.add(tuple(sorted(((x,),) + p)))
        for i, g in enumerate(p):
            out.add(tuple(sorted(p[:i] + p[i+1:] + (tuple(sorted(g + (x,))),))))
    return tuple(sorted(out))


@lru_cache(None)
def realizations(w, y):
    if not y:
        return ((),) if not w else ()
    target = y[0]
    out = set()
    entries = tuple(sorted(Counter(w).items()))
    for counts in product(*(range(n+1) for _, n in entries)):
        g = tuple(x for (x, _), n in zip(entries, counts) for _ in range(n))
        if g and total(g) == target:
            for p in realizations(subtract(w, g), y[1:]):
                out.add(tuple(sorted((g,) + p)))
    return tuple(sorted(out))


def content(f):
    return tuple(sorted(x for g in f for x in g))


def family_value(w, f):
    return tuple(sorted(subtract(w, content(f)) + tuple(total(g) for g in f)))


def data(w, y, rs=None):
    rs = realizations(w, y) if rs is None else rs
    ds = set()
    for r in rs:
        for pp in product(*(partitions(g) for g in r)):
            ds.add(tuple(sorted(g for p in pp for g in p if len(g) >= 2)))
    fibres = defaultdict(list)
    for f in ds:
        fibres[family_value(w, f)].append(f)
    reduced = all(any((v,) not in r for r in rs) for v in set(y))
    prop_l = all(len({content(f) for f in fs}) == 1 for fs in fibres.values())
    ms = {g for f in ds for g in f}
    sf = all(total(g) not in w for g in ms)
    return rs, ds, fibres, reduced, prop_l, ms, sf


def graph(w, fibres):
    nodes = tuple(sorted(fibres))
    index = {z: i for i, z in enumerate(nodes)}
    edges = set()
    for i, z in enumerate(nodes):
        for a, b in combinations(range(len(z)), 2):
            zz = tuple(sorted(z[:a] + z[a+1:b] + z[b+1:] + (add(z[a], z[b]),)))
            if zz in index:
                edges.add((i, index[zz]))
    return [len(w)-len(z) for z in nodes], edges


def family_graph(ds):
    nodes = tuple(sorted(ds))
    index = {f: i for i, f in enumerate(nodes)}
    edges = set()
    for i, f in enumerate(nodes):
        for j, g in enumerate(f):
            for split in partitions(g):
                if len(split) == 2:
                    lower = tuple(sorted(f[:j] + f[j+1:] + tuple(h for h in split if len(h) >= 2)))
                    assert lower in index
                    edges.add((index[lower], i))
    return [sum(len(g)-1 for g in f) for f in nodes], edges


def isomorphic(ga, gb):
    ra, ea = ga
    rb, eb = gb
    if Counter(ra) != Counter(rb) or len(ea) != len(eb):
        return False
    n = len(ra)
    pa = [{i for i, j in ea if j == v} for v in range(n)]
    sa = [{j for i, j in ea if i == v} for v in range(n)]
    pb = [{i for i, j in eb if j == v} for v in range(n)]
    sb = [{j for i, j in eb if i == v} for v in range(n)]
    ca, cb = ra, rb
    while True:
        aa = [(ca[v], tuple(sorted(ca[u] for u in pa[v])), tuple(sorted(ca[u] for u in sa[v]))) for v in range(n)]
        bb = [(cb[v], tuple(sorted(cb[u] for u in pb[v])), tuple(sorted(cb[u] for u in sb[v]))) for v in range(n)]
        labels = {s: i for i, s in enumerate(sorted(set(aa + bb)))}
        na, nb = [labels[s] for s in aa], [labels[s] for s in bb]
        if Counter(na) != Counter(nb):
            return False
        done = len(set(na)) == len(set(ca))
        ca, cb = na, nb
        if done:
            break
    mapping, used = {}, set()

    def search():
        if len(mapping) == n:
            return True
        best = None
        for v in range(n):
            if v in mapping:
                continue
            candidates = [u for u in range(n) if u not in used and ca[v] == cb[u]
                          and all(((v, x) in ea) == ((u, y) in eb)
                                  and ((x, v) in ea) == ((y, u) in eb)
                                  for x, y in mapping.items())]
            if not candidates:
                return False
            if best is None or len(candidates) < len(best[1]):
                best = v, candidates
        v, candidates = best
        for u in candidates:
            mapping[v] = u
            used.add(u)
            if search():
                return True
            used.remove(u)
            del mapping[v]
        return False

    return search()


def scalar(xs):
    return tuple((x,) for x in sorted(xs))


def rank_four_two_classes():
    counts = Counter()
    witness = None
    for values in combinations_with_replacement(range(1, 8), 6):
        w = scalar(values)
        tops = defaultdict(list)
        for r in partitions(w):
            if len(r) == 2:
                tops[tuple(sorted(total(g) for g in r))].append(r)
        for y, rs in tops.items():
            counts['pairs'] += 1
            _, ds, fibres, reduced, prop_l, _, _ = data(w, y, rs)
            if not (reduced and prop_l):
                continue
            counts['reduced_L'] += 1
            unequal = [(r, s, g, h) for r, s in combinations(rs, 2)
                       for g in r for h in s if len(g) != len(h) and total(g) == total(h)]
            if not unequal:
                continue
            counts['unequal_size_top_match'] += 1
            assert len(rs) == 2
            assert sorted(tuple(sorted(map(len, r))) for r in rs) == [(2, 4), (3, 3)]
            for z, fs in fibres.items():
                if z != y:
                    assert len(fs) == 1
            counts['lower_fibres'] += len(fibres)-1
            if witness is None:
                witness = {'W': values, 'y': y, 'realizations': rs, 'D': len(ds)}
    return {'counts': dict(counts), 'first_witness': witness}


def local_delta():
    ci = [([1, 1, 1, 3, 3, 3, 5], [2, 6, 9]),
          ([1, 2, 5, 5, 5, 8, 12], [10, 13, 15]),
          ([1, 1, 3, 3, 3, 5, 7], [6, 8, 9]),
          ([1, 1, 3, 3, 3, 3, 5], [4, 6, 9]),
          ([1, 3, 3, 3, 3, 3, 5], [6, 6, 9])]
    templates = []
    for ww, yy in ci:
        w, y = scalar(ww), scalar(yy)
        d = data(w, y)
        assert d[3] and d[4] and d[6]
        templates.append(graph(w, d[2]))
    counts = Counter()
    for c in range(1, 7):
        for x in range(1, 9):
            e = 2*c-x
            if not (x < e <= 8 and len({c, x, e}) == 3):
                continue
            core = scalar([c, c, c, x, e])
            for u, v in combinations_with_replacement(range(1, 9), 2):
                w = tuple(sorted(core + scalar([u, v])))
                y = scalar([2*c, 3*c, u+v])
                d = data(w, y)
                counts['residual_pair_presentations'] += 1
                if not (d[3] and d[4]):
                    continue
                counts['residual_pair_reduced_L'] += 1
                g = graph(w, d[2])
                matches = [i+1 for i, t in enumerate(templates) if isomorphic(g, t)]
                assert len(matches) <= 1
                forbidden = scalar([c, c, x, e])
                unprotected = forbidden not in d[5] and bool(matches)
                if unprotected:
                    counts['unprotected_residual_pair'] += 1
                    assert (matches == [5]) == (u == v == c)
                    if u+v == 2*c:
                        counts['unprotected_sum_2c'] += 1
                        assert u == v == c
                if u+v == 2*c:
                    a = tuple(sorted((scalar([c,c,c]), scalar([x,e]), scalar([u,v]))))
                    b = tuple(sorted((scalar([c,c]), scalar([c,x,e]), scalar([u,v]))))
                    assert a != b and a in d[1] and b in d[1]
                    assert family_value(w, a) == family_value(w, b)
                    counts['relation_generator_witness'] += 1
            for u in range(1, 9):
                for output in (2*c, 3*c):
                    w = tuple(sorted(core + scalar([u])))
                    y = scalar([5*c-output, output+u])
                    d = data(w, y)
                    counts['attachment_presentations'] += 1
                    if not (d[3] and d[4]):
                        continue
                    counts['attachment_reduced_L'] += 1
                    assert not any(isomorphic(graph(w, d[2]), t) for t in templates)
    return {'counts': dict(counts), 'template_sizes': [len(g[0]) for g in templates]}


def rhombus_products():
    result = []
    for k in range(5):
        pair_data = []
        gs = []
        for ww, yy, multiplier in [([1, 1, 3], [5], 4), ([1, 1, 1, 2], [2, 3], 5)]:
            w = tuple((x,) + (0,)*k for x in ww)
            y = tuple((x,) + (0,)*k for x in yy)
            for i in range(k):
                a = tuple(int(j == i+1) for j in range(k+1))
                w += (a, a)
                y += (add(a, a),)
            w, y = tuple(sorted(w)), tuple(sorted(y))
            d = data(w, y)
            assert d[3]
            assert len(d[1]) == multiplier * 2**k
            assert len(d[2]) == 4 * 2**k
            assert d[4] == (multiplier == 4)
            assert d[6] == (multiplier == 4)
            gs.append(graph(w, d[2]))
            pair_data.append({'realizations': len(d[0]), 'D': len(d[1]), 'interval': len(d[2]),
                              'L': d[4], 'sum_free': d[6]})
        assert isomorphic(*gs)
        result.append({'rank': k+2, 'pairs': pair_data})
    return result


def cited_examples():
    w = scalar([3, 4, 9, 13, 20, 21, 22, 25, 26, 27])
    y = scalar([44, 58, 68])
    d = data(w, y)
    ranks = Counter(len(w)-len(z) for z in d[2])
    sizes = Counter(map(len, d[2].values()))
    assert (len(d[0]), len(d[5]), len(d[1]), len(d[2])) == (4, 58, 1432, 1350)
    assert [ranks[i] for i in range(8)] == [1, 32, 193, 437, 450, 202, 34, 1]
    assert sizes == {1: 1274, 2: 71, 3: 4, 4: 1}
    assert d[3] and d[4]
    equal_size_examples = []
    graphs = []
    family_graphs = []
    for ww, yy in [([1, 1, 1, 1, 1, 2], [2, 2, 3]),
                   ([2, 2, 2, 2, 4, 4], [4, 6, 6])]:
        w, y = scalar(ww), scalar(yy)
        dd = data(w, y)
        assert dd[3] and not dd[4]
        assert len(dd[1]) == 8
        rr = Counter(len(w)-len(z) for z in dd[2])
        assert [rr[i] for i in range(4)] == [1, 2, 2, 1]
        equal_size_examples.append({'D': len(dd[1]), 'interval': len(dd[2]), 'L': dd[4]})
        graphs.append(graph(w, dd[2]))
        family_graphs.append(family_graph(dd[1]))
    assert isomorphic(*graphs)
    assert not isomorphic(*family_graphs)
    return {'example_3_1': {'realizations': len(d[0]), 'M': len(d[5]), 'D': len(d[1]),
                            'interval': len(d[2]), 'rank_numbers': [ranks[i] for i in range(8)],
                            'fibre_sizes': dict(sizes)},
            'equal_D_examples_line_309': equal_size_examples,
            'equal_D_family_posets_isomorphic': False}


if __name__ == '__main__':
    result = {'rank_four_two_classes': rank_four_two_classes(),
              'local_delta': local_delta(), 'rhombus_products': rhombus_products(),
              'cited_examples': cited_examples()}
    print(json.dumps(result, indent=2))
