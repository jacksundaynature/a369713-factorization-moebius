#!/usr/bin/env python3
"""Finite checks (C1)-(C4) for the proof of (S). Standard library only.

Objects. A group is a multiset of at least two colours (a sorted tuple of ints); a family is a finite multiset of
groups (a sorted tuple of groups). U is the poset of all families ordered by packing. By Lemma 3.1 of the paper on
lower intervals, the lower covers of a family arise by replacing one member E by: two groups P, E-P (|E|>=4), E-c
(|E|>=3), or nothing (|E|=2).

What is checked. For a family y, an *embedding* of a down-set S of U with y's proper part is an order isomorphism
gamma : S -> J onto a down-closed subset J of U. We take S = (down-set of y) minus {y}, i.e. the proper part.
(C3) and (C4) are about the proper part, because there y may equal R. In (C1) and (C2), y is always strictly below R
in the proof, and gamma restricts to an isomorphism of the whole down-set of y onto the down-set of gamma(y); (C2)
is checked for whole down-sets (full=True), (C1) for proper parts, which is stronger, since an isomorphism of the
whole down-set restricts to an embedding of the proper part.

Search. The non-empty elements of S are processed in an order in which every element comes after its lower covers
and its atoms. An atom is sent to a pair of old colours, or of one old and one new colour, or of two new colours
(equal or different); new colours are numbered in order of appearance, so the search is complete up to renaming
the colours of the image, and there is no bound on the number of colours. An element f of rank >= 2 is sent to an
element z of U with LC(z) = gamma(LC(f)) exactly (as a set), z not used before. Such z covers gamma(f') for any
lower cover f' of f, so z is found among the upper covers of gamma(f'); and every colour of z already occurs in an
atom below z (a colour c in a group G of size >= 2 lies in a pair of G), so no new colour is needed above rank one.
Equality of the sets of lower covers at every element makes gamma an isomorphism onto a down-closed set.

Why the letters a..f suffice on the source side. Each check is about explicitly listed families y; up to renaming
colours every case needed in the proof is one of them: a group of size four is one of aaaa, aaab, aabb, aabc, abcd,
and a pair added to it uses at most two further colours (C1); a pair F added in (C2) uses at most two colours
besides a, b, c, so a..e cover all cases; the other families are listed completely.

Every assertion below is checked with `assert`; the program prints a line per check and 'ALL CHECKS PASSED'.
"""
import itertools, sys, time
from functools import lru_cache

def G(s):   # 'aab' -> (0,0,1)
    return tuple(sorted('abcdefgh'.index(ch) for ch in s))
def F(s):   # 'aa aab' -> family
    return tuple(sorted(G(w) for w in s.split()))
def nf(groups): return tuple(sorted(tuple(sorted(g)) for g in groups))
def rk(f): return sum(len(g) - 1 for g in f)
def show(f): return ' '.join(''.join('abcdefghijklmnop'[c] for c in g) for g in f) or '0'

def splits(E):
    out = set()
    if len(E) >= 4:
        idx = range(len(E))
        for r in range(2, len(E) - 1):
            for S in itertools.combinations(idx, r):
                P = tuple(E[i] for i in S); Q = tuple(E[i] for i in idx if i not in S)
                out.add(tuple(sorted((P, Q))))
    if len(E) >= 3:
        for c in set(E):
            L = list(E); L.remove(c); out.add((tuple(L),))
    if len(E) == 2:
        out.add(())
    return out

@lru_cache(None)
def lowc(f):
    s = set()
    for i, E in enumerate(f):
        if E in f[:i]: continue
        rest = list(f[:i] + f[i + 1:])
        for rep in splits(E): s.add(nf(rest + list(rep)))
    return frozenset(s)

def upc(f, nc):
    """upper covers of f in U using colours 0..nc-1"""
    s = set()
    for a in range(nc):
        for b in range(a, nc): s.add(nf(list(f) + [(a, b)]))
        for i in range(len(f)): s.add(nf(list(f[:i]) + [f[i] + (a,)] + list(f[i + 1:])))
    for i in range(len(f)):
        for j in range(i):
            s.add(nf([g for k, g in enumerate(f) if k not in (i, j)] + [f[i] + f[j]]))
    return s

@lru_cache(None)
def cand(S, nc):
    s0 = min(S, key=lambda t: (rk(t), t))
    return tuple(z for z in upc(s0, nc) if lowc(z) == S)

def downset(y):
    seen = {y}; todo = [y]
    while todo:
        f = todo.pop()
        for g in lowc(f):
            if g not in seen: seen.add(g); todo.append(g)
    return seen

def embeddings(y, visit, full=False):
    """call visit(gamma) for every embedding of the proper part of y (full=False) or of the whole down-set of y
    (full=True), up to renaming target colours"""
    E = [f for f in downset(y) if f and (full or f != y)]
    atoms = sorted(f for f in E if rk(f) == 1); pos = {a: i for i, a in enumerate(atoms)}
    below = {}
    def at(f):
        if f not in below: below[f] = {f} if rk(f) == 1 else set().union(*[at(g) for g in lowc(f) if g])
        return below[f]
    E.sort(key=lambda f: (max(pos[a] for a in at(f)), rk(f), f))
    LC = {f: frozenset(lowc(f)) for f in E}
    g = {(): ()}; used = set()
    def rec(i, nc):
        if i == len(E):
            visit(g); return
        f = E[i]
        if rk(f) == 1:
            ch = [((a, b), nc) for a in range(nc) for b in range(a, nc)] + [((a, nc), nc + 1) for a in range(nc)] \
                 + [((nc, nc), nc + 1), ((nc, nc + 1), nc + 2)]
            ch = [((p,), n2) for p, n2 in ch]
        else:
            ch = [(z, nc) for z in cand(frozenset(g[x] for x in LC[f]), nc)]
        for z, n2 in ch:
            if z in used: continue
            g[f] = z; used.add(z); rec(i + 1, n2); used.discard(z); del g[f]
    rec(0, 0)

def simple_sets(y, xs, full=False):
    """the set of subsets of xs that are mapped to simple elements together, over all embeddings"""
    xs = [F(x) if isinstance(x, str) else x for x in xs]
    D = downset(y)
    for x in xs: assert x in D and x != y, (show(y), show(x))
    seen = set(); n = [0]
    def visit(g):
        n[0] += 1; seen.add(frozenset(show(x) for x in xs if len(g[x]) == 1))
    embeddings(y, visit, full)
    assert n[0] > 0
    return seen, n[0]

def never(y, xs, label, full=False):
    y = F(y) if isinstance(y, str) else y
    seen, n = simple_sets(y, xs, full)
    bad = [s for s in seen if s]
    assert not bad, (label, show(y), bad)
    return n

def never_jointly(y, pairs, label):
    seen, n = simple_sets(F(y), sorted({x for p in pairs for x in p}))
    for p in pairs:
        assert not any(set(p) <= s for s in seen), (label, y, p)
    return n

def main():
    t0 = time.time()
    # positive control: the twins exist, so the search can produce simple images
    seen, _ = simple_sets(F('aa ab ac'), ['aa ab'])
    assert frozenset({'aa ab'}) in seen
    seen, _ = simple_sets(F('aa aa ab'), ['aa aa'])
    assert frozenset({'aa aa'}) in seen
    seen, _ = simple_sets(F('aa aa aaa'), ['aa aaa'])
    assert frozenset({'aa aaa'}) in seen
    print('controls: twin images are found')
    # without g != h, Lemma S fails: in {aaa,aa,bb,bb} the element {aa,aa} (one aa inside aaa) can be simple
    seen, _ = simple_sets(F('aaa aa bb bb'), ['aa aa'])
    assert frozenset({'aa aa'}) in seen
    print('remark: {aa,aa} can be simple in the proper part of {aaa,aa,bb,bb}')

    # (C1) Q a group of size four, h a pair: no {g,h} with g != h is simple in {Q,h}
    pairs = [a + b for a, b in itertools.combinations_with_replacement('abcdef', 2)]
    k = 0
    for Q in ['aaaa', 'aaab', 'aabb', 'aabc', 'abcd']:
        for h in pairs:
            y = F(Q + ' ' + h); D = downset(y)
            xs = [x for x in D if len(x) == 2 and rk(x) == 2 and G(h) in x and x[0] != x[1]]
            never(y, xs, 'C1'); k += 1
    print(f'(C1) {k} families {{Q,h}}: no {{g,h}}, g != h, is simple')

    # (C2) rank-four families
    c2 = [('aab aac', ['aa aa']), ('aab aab', ['aa aa']), ('aaa aab', ['aa aa']),
          ('aa aabb', ['aa aa']), ('aa aabc', ['aa aa']), ('aa aaaa', ['aa aa']),
          ('aab aab', ['ab ab']), ('aab abb', ['ab ab']), ('aab abc', ['ab ab']), ('abc abc', ['ab ab']),
          ('abc abd', ['ab ab']),
          ('ab aabb', ['ab ab']), ('ab aabc', ['ab ab']), ('ab abcc', ['ab ab']), ('ab abcd', ['ab ab']),
          ('aaa aaa', ['aa aaa']), ('aaa aab', ['aa aaa']), ('aa aa aaa', ['aa aaa'])]
    c2 += [('ab abc ' + m, ['ab ab']) for m in [a + b for a, b in itertools.combinations_with_replacement('abcde', 2)]]
    for y, xs in c2: never(y, xs, 'C2', full=True)
    print(f'(C2) {len(c2)} families y (whole down-sets): the stated element is never simple')

    # (C3) proper parts
    never_jointly('aa ab aab', [('aa aa', 'ab ab')], 'C3')
    never('aa ab aaab', ['ab ab'], 'C3')
    never('aa bb aaabbb', ['aa aaa', 'bb bbb'], 'C3')
    never('ab aaaab', ['ab ab'], 'C3')
    print('(C3) {aa,ab,aab}: {aa,aa},{ab,ab} not both simple; {aa,ab,aaab}: {ab,ab} never; '
          '{aa,bb,aaabbb}: {aaa,aa},{bbb,bb} never; {ab,aaaab}: {ab,ab} never')

    # (C4) proper parts
    for Q in ['aaaab', 'aaabb', 'aaabc']: never('aa ' + Q, ['aa aaa'], 'C4')
    print('(C4) {aa,Q}, Q in aaaab, aaabb, aaabc: {aaa,aa} never simple')
    print(f'ALL CHECKS PASSED ({time.time() - t0:.0f} s)')

if __name__ == '__main__':
    main()
