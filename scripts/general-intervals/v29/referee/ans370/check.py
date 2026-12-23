"""Independent finite checks for REQ-370, using multiset definitions only."""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
import json


def canon(items):
    return tuple(sorted(items))


def sub(a, b):
    ca, cb = Counter(a), Counter(b)
    assert not (cb - ca), (a, b)
    return canon((ca - cb).elements())


def contained(a, b):
    return not (Counter(a) - Counter(b))


def overlap(a, b):
    return sum((Counter(a) & Counter(b)).values()) >= 2


@lru_cache(None)
def subsets(t):
    c = Counter(t)
    keys = sorted(c)
    return tuple(tuple(v for v, n in zip(keys, ns) for _ in range(n))
                 for ns in product(*(range(c[v] + 1) for v in keys)))


def content(f):
    return canon(v for g in f for v in g)


def signature(f):
    return content(f), canon(sum(g) for g in f)


@lru_cache(None)
def single_lower(t):
    groups = sorted(s for s in subsets(t) if len(s) >= 2)
    out = {()}

    def rec(rem, start, f):
        for i in range(start, len(groups)):
            g = groups[i]
            if contained(g, rem):
                nf = f + (g,)
                out.add(nf)
                rec(sub(rem, g), i, nf)

    rec(t, 0, ())
    return out


def lower(f):
    out = {()}
    for g in f:
        out = {canon(a + b) for a in out for b in single_lower(g)}
    return out


@lru_cache(None)
def packs(f, g):
    if not f:
        return True
    h = max(f, key=lambda t: (len(t), t))
    rest = sub(f, (h,))
    for b in set(g):
        if contained(h, b):
            bins = list(sub(g, (b,)))
            rem = sub(b, h)
            if len(rem) >= 2:
                bins.append(rem)
            if packs(rest, canon(bins)):
                return True
    return False


def realizations(w, y):
    out = set()

    def rec(rem, ys, f):
        if not ys:
            if not rem:
                out.add(canon(f))
            return
        for g in subsets(rem):
            if len(g) >= 2 and sum(g) == ys[0]:
                rec(sub(rem, g), ys[1:], f + (g,))

    rec(canon(w), canon(y), ())
    return sorted(out)


def shape(g):
    c = Counter(g)
    if len(g) == 3:
        for u, n in c.items():
            if n >= 2:
                return ('T3a' if n == 3 else 'T2'), u
    if len(g) == 4:
        for u, n in c.items():
            if n >= 3:
                return ('T4a' if n == 4 else 'T3b'), u
    return None


def expansion(g):
    typ, u = shape(g)
    if typ == 'T2':
        v = next(v for v in g if v != u)
        return canon(((u, u), canon((u, v))))
    if typ == 'T3a':
        return ((u, u), (u, u))
    if typ == 'T3b':
        v = next(v for v in g if v != u)
        return ((u, u), canon((u, u, v)))
    return ((u, u), (u, u, u))


def rewrite(f, x):
    return canon(h for g in f for h in (expansion(g) if g in x else (g,)))


def sources(r, x):
    out = {}
    for g in r:
        for h in (expansion(g) if g in x else (g,)):
            assert h not in out or out[h] == g
            out[h] = g
    return out


def deletion(r, x, m):
    s = sources(r, x)[m]
    if s == m:
        return sub(r, (m,))
    comp = sub(expansion(s), (m,))
    assert len(comp) == 1 and comp[0] not in x
    return canon(sub(r, (s,)) + comp)


def system(w, y, x):
    w, y = canon(w), canon(y)
    x = set(map(canon, x))
    rs = realizations(w, y)
    assert rs
    ds = set().union(*(lower(r) for r in rs))
    ms = {g for f in ds for g in f}
    assert all(v in content(tuple(ms)) for v in set(w))
    assert not ({sum(g) for g in ms} & set(w))
    for g in x:
        typ, u = shape(g)
        assert g in ms
        assert not any(packs(expansion(g), r) for r in rs)
        for r in rs:
            if g in r:
                for c in sub(r, (g,)):
                    assert c.count(u) <= 1
                    assert typ != 'T2' or not overlap(c, g)
            for c in r:
                if contained(g, c):
                    assert c in x
                    assert c == g or (g == (u, u, u) and shape(c)[0] == 'T3b')
        if typ == 'T3b':
            assert (u, u, u) in x
    es = {rewrite(f, x): f for f in ds}
    assert len(es) == len(ds)
    for r in rs:
        assert lower(rewrite(r, x)) == {rewrite(f, x) for f in lower(r)}
    er = {r: rewrite(r, x) for r in rs}
    l0 = 0
    for r in rs:
        sr = sources(r, x)
        for s in rs:
            ss = sources(s, x)
            for m in sr.keys() & ss.keys():
                fr, fs = deletion(r, x, m), deletion(s, x, m)
                assert fr in ds and fs in ds and fr not in rs and fs not in rs
                assert rewrite(fr, x) == sub(er[r], (m,))
                assert rewrite(fs, x) == sub(er[s], (m,))
                assert (signature(fr) == signature(fs)) == (sr[m] == ss[m])
                l0 += 1
    return dict(w=w, y=y, x=x, rs=rs, ds=ds, es=es, er=er, l0=l0)


def restriction(f, u):
    return canon(g for g in f if any(contained(g, h) for h in u))


def unit(a, u):
    assert u and any(contained(u, e) for e in a['er'].values())
    for e in a['er'].values():
        if contained(u, e):
            assert not any(overlap(g, h) for g in sub(e, u) for h in u)
        else:
            assert not any(overlap(g, h) for g in e for h in u)
    for e, f in a['es'].items():
        for d, h in a['es'].items():
            if f in a['rs'] or h in a['rs'] or signature(f) != signature(h):
                continue
            ef, dh = restriction(e, u), restriction(d, u)
            assert ef == dh or (ef in ((), u) and dh in ((), u))


def check_move(a, b, phi, units=(), kernel_map=None):
    kernel_map = kernel_map or {}
    alpha = {f: b['es'][phi(e)] for e, f in a['es'].items()}
    assert set(alpha.values()) == b['ds'] and len(alpha) == len(set(alpha.values()))
    assert {alpha[r] for r in a['rs']} == set(b['rs'])
    comparisons = 0
    for f in a['ds']:
        for g in a['ds']:
            assert packs(f, g) == packs(alpha[f], alpha[g])
            assert (signature(f) == signature(g)) == (signature(alpha[f]) == signature(alpha[g]))
            comparisons += 1
    l1 = l3 = crossing_count = 0
    for r in a['rs']:
        for s in a['rs']:
            sr, ss = sources(r, a['x']), sources(s, a['x'])
            tr, ts = sources(alpha[r], b['x']), sources(alpha[s], b['x'])
            for k in sr.keys() & ss.keys():
                if k in kernel_map:
                    kk = kernel_map[k]
                    assert (sr[k] == ss[k]) == (tr[kk] == ts[kk])
                    l1 += 1
            for u, v in units:
                if contained(u, a['er'][r]) and contained(u, a['er'][s]):
                    assert all(sr[k] == ss[k] for k in u) == all(tr[k] == ts[k] for k in v)
                    l3 += 1
            for g in set(r) & a['x'] - set(s):
                for k in set(expansion(g)) & ss.keys():
                    assert sr[k] != ss[k]
                    if k in kernel_map:
                        targets = (kernel_map[k],)
                    else:
                        targets = next(v for u, v in units if k in u)
                    assert any(tr[kk] != ts[kk] for kk in targets)
                    crossing_count += 1
    return dict(realizations=(len(a['rs']), len(b['rs'])),
                families=(len(a['ds']), len(b['ds'])),
                ordered_comparisons=comparisons, l0=a['l0'] + b['l0'],
                l1=l1, l3=l3, crossings=crossing_count)


def main():
    results = {}
    a = system([3, 3, 5, 5, 7], [10, 13], [(3, 5, 5), (3, 3, 7)])
    u = canon(((5, 5), (3, 7)))
    unit(a, u)
    swap = {(5, 5): (3, 7), (3, 7): (5, 5)}
    phi = lambda e: canon(swap.get(g, g) for g in e)
    results['class_crossings_larger_unit_swap'] = check_move(
        a, a, phi, [(u, u)], {(3, 3): (3, 3), (3, 5): (3, 5)})
    results['class_crossings_kernel_swap'] = check_move(
        a, a, phi, (), {g: swap.get(g, g) for e in a['er'].values() for g in e})
    v = ((5, 5),)
    unit(a, v)
    results['singleton_pair_unit'] = check_move(
        a, a, lambda e: e, [(v, v)],
        {g: g for e in a['er'].values() for g in e})

    a = system([7, 10, 10, 11, 13, 17], [31, 37], [(10, 10, 11), (10, 10, 17)])
    results['shared_crossing'] = check_move(
        a, a, lambda e: e, (), {g: g for e in a['er'].values() for g in e})

    a = system([1, 1, 1, 1, 4, 4], [5, 7], [(1, 1, 1), (1, 1, 1, 4)])
    b = system([1, 1, 1, 1, 1, 4, 4], [2, 5, 6], [])
    results['T3b_one_sided'] = check_move(
        a, b, lambda e: e, (), {g: g for e in a['er'].values() for g in e})
    a = system([1, 1, 1], [3], [(1, 1, 1)])
    b = system([1, 1, 1, 1], [2, 2], [])
    results['T3a_repeated_member'] = check_move(a, b, lambda e: e, (), {(1, 1): (1, 1)})
    a = system([1, 1, 1, 1], [4], [(1, 1, 1, 1)])
    b = system([1, 1, 1, 1, 1], [2, 3], [])
    results['T4a_triple_member'] = check_move(
        a, b, lambda e: e, (), {(1, 1): (1, 1), (1, 1, 1): (1, 1, 1)})

    # A genuinely non-memberwise unit map. Deleting the expanded pair
    # leaves a whole T2 group whose image has two members, one of which
    # can decode together with a member outside the unit.
    h = (1000, 1000, 10000)
    g = (1000000, 1000000, 10000000)
    hp = (1000, 1000)
    gp = (1000000, 1000000)
    gq = (1000000, 10000000)
    p = (100000000, 100000001)
    q = (10000000000, 10000000001)
    base_w = [3, 3, 5, 5, 7]
    xx = [(3, 5, 5), (3, 3, 7), h]
    a = system(base_w + list(h) + list(g), [10, 13, sum(h), sum(g)], xx)
    b = system(base_w + list(h) + list(p) + list(q), [10, 13, sum(h), sum(p), sum(q)], xx)
    u, v = canon((hp, g)), canon((hp, p, q))
    unit(a, u)
    unit(b, v)
    replacements = {hp: (p,), gp: (hp,), gq: (q,), g: canon((hp, q))}

    def phi_nonmemberwise(e):
        return canon(k for z in e for k in replacements.get(z, (z,)))

    results['nonmemberwise_unit_with_partial_expansion'] = check_move(
        a, b, phi_nonmemberwise, [(u, v)],
        {z: z for e in a['er'].values() for z in e if z not in u})

    a = system([1, 3, 5, 5, 7, 11], [13, 19], [(3, 5, 5)])
    assert all(sources(r, a['x'])[m] == sources(s, a['x'])[m]
               for r, s in product(a['rs'], repeat=2)
               for m in sources(r, a['x']).keys() & sources(s, a['x']).keys())
    assert overlap((3, 5, 5), (3, 5, 11))
    assert len({content(e) for e in a['er'].values()}) == 2
    results['stable_sources_do_not_imply_overlap_isolation'] = dict(
        realizations=a['rs'], families=len(a['ds']), l0=a['l0'],
        rewritten=[dict(content=content(e), sums=canon(sum(z) for z in e))
                   for e in a['er'].values()])

    w = [3, 12, 12, 15, 16, 16, 21, 22, 23]
    y = [24, 35, 38, 43]
    a = system(w, y, [(3, 16, 16)])
    # Identity is a two-sided move with X=X'. Source stability does not
    # imply constancy of the content of the raw rewritten realizations.
    for r, s in product(a['rs'], repeat=2):
        sr, ss = sources(r, a['x']), sources(s, a['x'])
        assert all(sr[m] == ss[m] for m in sr.keys() & ss.keys())
    raw = [dict(content=list(content(e)), sums=list(canon(sum(g) for g in e)),
                members=len(e)) for e in a['er'].values()]
    assert len({tuple(z['content']) for z in raw}) == 2
    results['raw_intermediate_obstruction'] = dict(
        realizations=len(a['rs']), families=len(a['ds']), l0=a['l0'], rewritten=raw)

    print(json.dumps(results, indent=2))
    with open('check_results.json', 'w') as f:
        json.dump(results, f, indent=2)


if __name__ == '__main__':
    main()
