"""Independent finite check of Example Q.3, directly from packing definitions."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations
import json

VALUES = (16, 27, 38)
ZERO = (0, 0, 0)

def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))

def le(a, b):
    return all(x <= y for x, y in zip(a, b))

def content(f):
    return tuple(sum(g[i] for g in f) for i in range(3))

def sigma(g):
    return sum(x*v for x, v in zip(g, VALUES))

def groups(cap):
    return tuple(g for g in product(*(range(x+1) for x in cap)) if sum(g) >= 2)

def word(g):
    return ''.join(c*n for c, n in zip('uvw', g))

def show(f):
    return [word(g) for g in f]

@lru_cache(None)
def below_group(g):
    gs = groups(g)
    out = set()
    def visit(rem, start, f):
        out.add(f)
        for i in range(start, len(gs)):
            q = gs[i]
            if le(q, rem):
                visit(sub(rem, q), i, f+(q,))
    visit(g, 0, ())
    return frozenset(out)

def below(f):
    out = {()}
    for g in f:
        out = {tuple(sorted(a+b)) for a in out for b in below_group(g)}
    return out

def realizations(cap, targets):
    # Enumerate classes by target sums, with no given realization as input.
    all_subs = tuple(product(*(range(x+1) for x in cap)))
    choices = {s: [g for g in all_subs if sigma(g) == s and sum(g)] for s in targets}
    out = set()
    def visit(rem, i, f):
        if i == len(targets):
            if rem == ZERO:
                out.add(tuple(sorted(g for g in f if sum(g) >= 2)))
            return
        for g in choices[targets[i]]:
            if le(g, rem):
                visit(sub(rem, g), i+1, f+(g,))
    visit(cap, 0, ())
    return sorted(out)

def system(cap, targets):
    rs = realizations(cap, targets)
    ds = sorted(set().union(*(below(r) for r in rs)))
    idx = {f:i for i,f in enumerate(ds)}
    lows = [set(map(idx.__getitem__, below(f))) for f in ds]
    def eq_key(f):
        rem = sub(cap, content(f))
        return tuple(sorted([s for g in f for s in [sigma(g)]] +
                            [v for v,n in zip(VALUES, rem) for _ in range(n)]))
    keys = [eq_key(f) for f in ds]
    eq = [{j for j,k in enumerate(keys) if k == keys[i]} for i in range(len(ds))]
    ups = [{j for j in range(len(ds)) if i in lows[j]} for i in range(len(ds))]
    return dict(cap=cap, targets=targets, rs=rs, ds=ds, idx=idx, lows=lows, ups=ups, eq=eq)

def overlap(g,h):
    return sum(min(x,y) for x,y in zip(g,h)) >= 2

def restriction(f,u):
    return tuple(g for g in f if any(le(g,h) for h in u))

def units(s):
    candidates = set()
    for r in s['rs']:
        for mask in range(1, 1 << len(r)):
            candidates.add(tuple(g for i,g in enumerate(r) if mask >> i & 1))
    u1s, us, failures = [], [], []
    for u in sorted(candidates):
        def u1(r):
            if not any(overlap(g,h) for g in r for h in u):
                return True
            if Counter(u) - Counter(r):
                return False
            rest = list((Counter(r)-Counter(u)).elements())
            return not any(overlap(g,h) for g in rest for h in u)
        if not all(u1(r) for r in s['rs']):
            continue
        u1s.append(u)
        witness = None
        for i,f in enumerate(s['ds']):
            if f in s['rs']:
                continue
            for j in s['eq'][i]:
                h = s['ds'][j]
                a,b = restriction(f,u),restriction(h,u)
                if a != b and not (a in ((),u) and b in ((),u)):
                    witness = (f,h,a,b)
                    break
            if witness:
                break
        if witness:
            failures.append((show(u), [show(f) for f in witness]))
        else:
            us.append(u)
    return u1s, us, failures

def enumerate_isomorphisms(a,b):
    # Simultaneous colour refinement on the two full orders plus equivalence.
    n = len(a['ds'])
    colors = [[0]*n, [0]*n]
    systems = (a,b)
    while True:
        signatures = []
        for side,s in enumerate(systems):
            c = colors[side]
            signatures.append([(c[i], tuple(sorted(Counter(c[j] for j in s['lows'][i]).items())),
                                tuple(sorted(Counter(c[j] for j in s['ups'][i]).items())),
                                tuple(sorted(Counter(c[j] for j in s['eq'][i]).items()))) for i in range(n)])
        labels = {x:i for i,x in enumerate(sorted(set(signatures[0]+signatures[1])))}
        new = [[labels[x] for x in sigs] for sigs in signatures]
        if new == colors:
            break
        colors = new
    assert Counter(colors[0]) == Counter(colors[1])
    candidates = {i: {j for j in range(n) if colors[0][i] == colors[1][j]} for i in range(n)}
    found = []
    def search(mapping, used):
        if len(mapping) == n:
            found.append(dict(mapping))
            return
        best = None
        for i in range(n):
            if i in mapping:
                continue
            opts = [j for j in candidates[i]-used if all(
                (k in a['lows'][i]) == (v in b['lows'][j]) and
                (k in a['ups'][i]) == (v in b['ups'][j]) and
                (k in a['eq'][i]) == (v in b['eq'][j]) for k,v in mapping.items())]
            if not opts:
                return
            if best is None or len(opts) < len(best[1]):
                best = (i,opts)
        i,opts = best
        for j in opts:
            mapping[i] = j
            search(mapping, used | {j})
            del mapping[i]
    search({},set())
    return found, sorted(Counter(colors[0]).values())

def main():
    a = system((4,6,1), (54,54,75,81))
    b = system((5,6,1), (32,54,54,59,81))
    x = {(3,0,0),(3,1,0)}
    expansion = {(3,0,0):((2,0,0),(2,0,0)), (3,1,0):((2,0,0),(2,1,0))}
    def alpha(f):
        return tuple(sorted(h for g in f for h in expansion.get(g,(g,))))
    mapping = {i:b['idx'][alpha(f)] for i,f in enumerate(a['ds'])}
    assert len(set(mapping.values())) == len(a['ds']) == len(b['ds'])
    for i in range(len(a['ds'])):
        assert {mapping[j] for j in a['lows'][i]} == b['lows'][mapping[i]]
        assert {mapping[j] for j in a['eq'][i]} == b['eq'][mapping[i]]
    # Verify admissibility directly for the given X.
    for g in x:
        for r in a['rs']:
            if g in r:
                assert all(h == g or h[0] <= 1 for h in r)
            for h in r:
                if le(g,h):
                    assert h in x and (g == h or (g == (3,0,0) and h == (3,1,0)))
        assert tuple(sorted(expansion[g])) not in a['idx']
    assert (3,0,0) in x
    ma = {g for f in a['ds'] for g in f}
    mb = {g for f in b['ds'] for g in f}
    assert ma-x == mb
    assert {alpha(r) for r in a['rs']} == set(b['rs'])
    for s in (a,b):
        assert not set(s['targets']) & set(VALUES)
        assert all(sigma(g) not in VALUES for f in s['ds'] for g in f)
    isos, cells = enumerate_isomorphisms(a,b)
    assert mapping in isos
    u1a, ua, fa = units(a)
    u1b, ub, fb = units(b)
    out = dict(realizations_A=[show(r) for r in a['rs']], realizations_B=[show(r) for r in b['rs']],
               families=[len(s['ds']) for s in (a,b)], groups=[len(ma),len(mb)],
               equivalence_classes=[len({tuple(sorted(e)) for e in s['eq']}) for s in (a,b)],
               nontrivial_equivalence_class_sizes=[sorted({len(e) for e in s['eq'] if len(e)>1}) for s in (a,b)],
               isomorphisms=len(isos), refinement_cells=len(cells), largest_refinement_cell=max(cells),
               U1_candidates_A=[show(u) for u in u1a], units_A=[show(u) for u in ua], U2_failures_A=fa,
               U1_candidates_B=[show(u) for u in u1b], units_B=[show(u) for u in ub], U2_failures_B=fb,
               checks='Expansion is a bijection preserving the full order and equivalence; admissibility, core identity and realization matching verified.')
    print(json.dumps(out,indent=2))

if __name__ == '__main__':
    main()
