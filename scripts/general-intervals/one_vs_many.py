"""Finite part (n = 4, 5, 6) of Theorem 4.1: which sum-free U(T), |T| = n, are isomorphic to the down-set
of a non-simple element Z?  No bound on the size or dimension of the values is assumed: for each pattern all
relation types (reltypes.py) are used.

Patterns of Z (families written with letters), for T with the multiplicities lam:
  A: <T-w, pi>, pi any pair (old letters or new ones), if every other value w' of T has T-w' in the table for n-1;
  B: if all T-w are in the table: a partner of some T-w with one letter added to a group, or with a new pair.
Only patterns whose number of pairs (in the given family) is at most the number of atoms of U(T) are kept.
Shortcut: if Z consists of three pairs, has exactly as many different pairs as U(T) has atoms, and only one
family of these pairs has its content, only the type without relations is needed (see the paper).
The table for n = 3 is proved by hand.  Output: a manifest with all counts."""
import sys, time
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from posets import interval, iso, sum_free, realizations, groups, families, element, total
from reltypes import reltypes

def canon(fam):
    L = sorted({a for g in fam for a in g}); best = None
    for p in permutations(range(len(L))):
        m = dict(zip(L, p)); c = tuple(sorted(tuple(sorted(m[a] for a in g)) for g in fam))
        if best is None or c < best: best = c
    return best
def pairs(fam): return {tuple(sorted(p)) for g in fam for p in combinations(g, 2)}
def show(fam): return '<' + ','.join(''.join('uvwxyz'[a] for a in g) for g in fam) + '>'
def shape(g): return tuple(sorted(Counter(g).values(), reverse=True))
def partitions(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p

TABLE = {3: {(2, 1): [canon(g) for g in [((0, 0), (0, 1)), ((0, 0), (1, 1)), ((0, 0), (1, 2)), ((0, 1), (0, 2)), ((0, 1), (2, 3))]],
             (3,): [canon(g) for g in [((0, 0), (0, 0)), ((0, 1), (0, 1))]]}}

def patterns(lam, n):
    T = [i for i, l in enumerate(lam) for _ in range(l)]; atoms = len(pairs([T])); tab = TABLE[n - 1]
    minus = lambda i: T[:T.index(i)] + T[T.index(i) + 1:]
    outside = [i for i in range(len(lam)) if not tab.get(shape(minus(i)))]
    A, B = set(), set()
    for i in range(len(lam)):
        if any(j != i for j in outside): continue
        G = minus(i); L = sorted(set(G)); new = [max(L) + 1, max(L) + 2]
        A |= {canon((tuple(G), pi)) for pi in combinations_with_replacement(L + new, 2)}
    if not outside:
        for i in range(len(lam)):
            for Y in tab[shape(minus(i))]:
                L = sorted({a for g in Y for a in g}); new = [max(L) + 1, max(L) + 2]
                for j in range(len(Y)):
                    B |= {canon(Y[:j] + (tuple(sorted(Y[j] + (x,))),) + Y[j + 1:]) for x in L + new[:1]}
                B |= {canon(Y + (pi,)) for pi in combinations_with_replacement(L + new, 2)}
    keep = lambda S: {Z for Z in S if len(pairs(Z)) <= atoms}
    return keep(A), keep(B), atoms

def shortcut(Z, atoms):
    if any(len(g) != 2 for g in Z): return False
    P = sorted(pairs(Z)); C = Counter(a for g in Z for a in g)
    return len(P) == atoms and 1 == sum(Counter(a for p in f for a in p) == C
                                        for f in combinations_with_replacement(P, len(Z)))

_rt, _ty = {}, {}
def types(fam, generic):
    """(number of relation types, list of (W, y, interval) for the sum-free ones)"""
    if (fam, generic) in _ty: return _ty[fam, generic]
    m = Counter(a for g in fam for a in g); lam = tuple(m[a] for a in sorted(m))
    if generic: rt = [((), [tuple(int(i == j) for j in range(len(lam))) for i in range(len(lam))])]
    else:
        if lam not in _rt: _rt[lam] = reltypes(lam)
        rt = _rt[lam]
    out = []
    for _, val in rt:
        W = tuple(sorted(val[a] for g in fam for a in g)); y = tuple(sorted(total([val[a] for a in g]) for g in fam))
        if sum_free(W, y): out.append((W, y, interval(W, y)))
    _ty[fam, generic] = (len(rt), out); return _ty[fam, generic]

def value_injective(W, y):
    D = families(realizations(W, y)); return len({element(W, z) for z in D}) == len(D)

if __name__ == '__main__':
    t0 = time.time()
    print('n; multiplicities of T; patterns A, B, A or B, shortcut; relation types of T (sum-free); of all Z (sum-free); pairs compared; isomorphic')
    for n in (4, 5, 6):
        TABLE[n] = {}
        for lam in partitions(n):
            A, B, atoms = patterns(lam, n); Z = sorted(A | B)
            if not Z: print(n, lam, 'no pattern (two values of type A)'); continue
            T = (tuple(i for i, l in enumerate(lam) for _ in range(l)),)
            nt, tt = types(T, False); found = {}; cmp = hit = nz = nzs = sc = 0
            for z in Z:
                s = shortcut(z, atoms); sc += s; k, tz = types(z, s); nz += k; nzs += len(tz)
                for W, y, I in tz:
                    for W1, y1, J in tt:
                        cmp += 1
                        if iso(J, I):
                            hit += 1; found[z] = found.get(z, 0) + 1
                            assert value_injective(W, y) and value_injective(W1, y1)
            TABLE[n][lam] = sorted(found)
            print(n, lam, '; patterns', len(A), len(B), len(Z), sc, '; T', nt, '(%d)' % len(tt), '; Z', nz, '(%d)' % nzs,
                  '; compared', cmp, '; isomorphic', hit, {show(z): c for z, c in sorted(found.items())}, flush=True)
    print('table:', {l: [show(z) for z in v] for n in (4, 5, 6) for l, v in TABLE[n].items() if v})
    print('all isomorphic pairs are value-injective on both sides')
    print('seconds', round(time.time() - t0), file=sys.stderr)
