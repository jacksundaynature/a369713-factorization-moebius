"""Independent finite checks for REQ-367; only standard-library definitions."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json

def group(xs):
    return tuple(sorted(xs))

def family(gs):
    return tuple(sorted(gs))

def content(f):
    return group(x for g in f for x in g)

def contained(a, b):
    return not (Counter(a) - Counter(b))

def subtract(a, b):
    assert contained(b, a)
    return tuple(sorted((Counter(a) - Counter(b)).elements()))

@lru_cache(None)
def subs(g):
    c = Counter(g)
    keys = sorted(c)
    return tuple(group(x for x, n in zip(keys, ns) for _ in range(n))
                 for ns in product(*(range(c[x] + 1) for x in keys)))

def shape(g):
    c = Counter(g)
    if len(g) == 3 and sorted(c.values()) == [1, 2]: return 'T2'
    if len(g) == 3 and len(c) == 1: return 'T3a'
    if len(g) == 4 and sorted(c.values()) == [1, 3]: return 'T3b'
    if len(g) == 4 and len(c) == 1: return 'T4a'
    return None

def eps(g):
    s = shape(g)
    u = Counter(g).most_common(1)[0][0]
    if s == 'T2':
        v = next(x for x in g if x != u)
        return family([(u, u), group([u, v])])
    if s == 'T3a': return ((u, u), (u, u))
    if s == 'T3b': return family([(u, u), subtract(g, (u,))])
    if s == 'T4a': return ((u, u), (u, u, u))
    raise ValueError(g)

def expand(f, X):
    return family(h for g in f for h in (eps(g) if g in X else [g]))

def overlap(g, h):
    return sum((Counter(g) & Counter(h)).values()) >= 2

@lru_cache(None)
def pack(f, r):
    if not f: return True
    g, rest = f[-1], f[:-1]
    for j, c in enumerate(r):
        if contained(g, c):
            rem = subtract(c, g)
            rr = family(r[:j] + r[j+1:] + ((rem,) if len(rem) >= 2 else ()))
            if pack(rest, rr): return True
    return False

def realizations(W, y):
    if not y: return ((),) if not W else ()
    out = set()
    for g in subs(W):
        if len(g) >= 1 and sum(g) == y[0]:
            for r in realizations(subtract(W, g), y[1:]): out.add(family([g] + list(r)))
    return tuple(sorted(out))

def down(r):
    M = sorted({g for c in r for g in subs(c) if len(g) >= 2})
    W = content(r)
    out = set()
    def rec(i, f, used):
        if i == len(M):
            if pack(family(f), r): out.add(family(f))
            return
        g = M[i]
        rec(i+1, f, used)
        while contained(group(used + g), W):
            f = f + [g]
            used = group(used + g)
            rec(i+1, f, used)
    rec(0, [], ())
    return out

class Pair:
    def __init__(self, W, y):
        self.W, self.y = group(W), group(y)
        self.R = realizations(self.W, self.y)
        self.M = {g for r in self.R for c in r for g in subs(c) if len(g) >= 2}
        self.D = set().union(*(down(r) for r in self.R))
        assert self.R and all(len(c) >= 2 for r in self.R for c in r)
        assert all(sum(g) not in self.W for g in self.M)

    def represented(self, f):
        return group(subtract(self.W, content(f)) + tuple(map(sum, f)))

def admissible(P, X):
    assert X <= P.M and all(shape(g) for g in X)
    for g in X:
        u = Counter(g).most_common(1)[0][0]
        assert eps(g) not in P.D
        for r in P.R:
            for c in r:
                if contained(g, c):
                    assert c in X and (c == g or shape(g) == 'T3a' and shape(c) == 'T3b')
            if g in r:
                rr = list(r); rr.remove(g)
                assert all(c.count(u) <= 1 and (shape(g) != 'T2' or not overlap(c, g)) for c in rr)
        if shape(g) == 'T3b': assert (u, u, u) in X

def verify_N(P, Q, X, Y, psi):
    admissible(P, X); admissible(Q, Y)
    assert set(psi) == P.M - X and set(psi.values()) == Q.M - Y
    assert len(set(psi.values())) == len(psi)
    for t in psi:
        left = {f for f in down((t,)) if all(d in psi for d in f)}
        right = down((psi[t],))
        assert {family(psi[d] for d in f) for f in left} == right
    decoding = {expand(f, Y): f for f in Q.D}
    assert len(decoding) == len(Q.D)
    alpha = {f: decoding[family(psi[g] for g in expand(f, X))] for f in P.D}
    assert set(alpha.values()) == Q.D and len(alpha) == len(Q.D)
    assert {alpha[r] for r in P.R} == set(Q.R)
    for f in P.D:
        for h in P.D:
            assert pack(f, h) == pack(alpha[f], alpha[h])
            assert (P.represented(f) == P.represented(h)) == (Q.represented(alpha[f]) == Q.represented(alpha[h]))
    return {'source_realizations': P.R, 'target_realizations': Q.R,
            'source_groups': len(P.M), 'target_groups': len(Q.M),
            'source_families': len(P.D), 'target_families': len(Q.D),
            'ordered_family_pairs': len(P.D)**2,
            'canonical_X': sorted(g for g in P.M if len(alpha[(g,)]) != 1),
            'star_failures': [(g, c) for g in X for r in P.R for c in r if c != g and overlap(g, c)]}

results = {}
# Exhaust the local uniqueness signature used in J.2, for entries 1,...,12.
origins = [g for n in (3, 4) for g in combinations_with_replacement(range(1, 13), n) if shape(g)]
signatures = {}
for g in origins:
    for i, m in enumerate(eps(g)):
        partner = eps(g)[1-i]
        delta = subtract(g, partner)
        sig = (m, delta, sum(g), sum(partner))
        signatures.setdefault(sig, set()).add(g)
collisions = 0
for gs in signatures.values():
    for g, h in combinations_with_replacement(sorted(gs), 2):
        if g == h: continue
        collisions += 1
        vals = set(g + h)
        forbidden = [q for s in (g, h) for q in subs(s) if len(q) >= 2 and sum(q) in vals]
        assert forbidden
results['local_origins'] = {'entry_range': [1, 12], 'shaped_groups': len(origins),
                           'distinct_origin_collisions': collisions,
                           'collisions_compatible_with_sum_freeness': 0}

# A one-sided T3b move, including the compulsory non-class T3a group.
P = Pair([1,1,1,4], [7]); Q = Pair([1,1,1,1,4], [2,6])
X = {(1,1,1), (1,1,1,4)}
results['T3b_nested'] = verify_N(P, Q, X, set(), {g:g for g in P.M-X})
# A T3b realization class overlapping a different class in the same realization.
P = Pair([1,1,1,1,4,4], [5,7]); Q = Pair([1,1,1,1,1,4,4], [2,5,6])
results['T3b_actual_class_overlap'] = verify_N(P, Q, X, set(), {g:g for g in P.M-X})
# A one-sided T4a move as a consistency check for the additional theorem.
P = Pair([1,1,1,1], [4]); Q = Pair([1,1,1,1,1], [2,3])
X = {(1,1,1,1)}
results['T4a_one_sided'] = verify_N(P, Q, X, set(), {g:g for g in P.M-X})
# The two examples in moveJ, with explicit rewritten automorphisms.
P = Pair([19,19,20,20,20,21,21,21], [40,59,62])
X = {(19,19,21), (19,20,20)}
psi = {g:g for g in P.M-X}
psi[(19,19)], psi[(19,20)] = (19,20), (19,19)
results['J_line_51'] = verify_N(P, P, X, X, psi)
P = Pair([9,9,22,22,35,35], [53,79])
X = {g for r in P.R for g in r}
psi = {g:g for g in P.M-X}
psi[(9,35)], psi[(22,22)] = (22,22), (9,35)
results['J_line_52'] = verify_N(P, P, X, X, psi)

with open('check_results.json', 'w') as f:
    json.dump(results, f, indent=2)
print(json.dumps(results, indent=2))
