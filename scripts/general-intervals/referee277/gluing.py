#!/usr/bin/env python3
"""For rank-3 reduced sum-free intervals with several realizations, test that every interval is
related by a local gluing (Definition 1.2 (a)(b)(c), checked directly by brute force over
size-preserving bijections of M) to the first interval of its isomorphism class.
Usage: python3 gluing.py scalar N | vec2 C"""
import sys, itertools
from collections import Counter
from census import analyse, build_poset, invariant, isomorphic, set_partitions, vsum

def sums_content(fam, dim):
    return Counter(vsum(g, dim) for g in fam), Counter(v for g in fam for v in g)

def approx(A, B, dim):
    sA, cA = sums_content(A, dim); sB, cB = sums_content(B, dim)
    return sA + cB == sB + cA

def sub(g, T):
    a, b = Counter(g), Counter(T)
    return all(b[k] >= v for k, v in a.items())

def is_gluing(psi, d1, d2, dim):
    M1, R1, D1 = d1; M2, R2, D2 = d2
    # (a): with |T| <= 3 only single members can fit in T (families of >= 2 groups have >= 4 elements)
    for T in M1:
        for g in M1:
            inc = sub(g, T)
            if inc != sub(psi[g], psi[T]): return False
    # (b)
    img = {tuple(sorted(psi[C] for C in R)) for R in R1}
    if img != R2: return False
    # (c)
    D1 = list(D1)
    for A, B in itertools.combinations_with_replacement(D1, 2):
        pA = tuple(sorted(psi[g] for g in A)); pB = tuple(sorted(psi[g] for g in B))
        if approx(A, B, dim) != approx(pA, pB, dim): return False
    return True

def find_gluing(d1, d2, dim):
    M1, M2 = d1[0], d2[0]
    if len(M1) != len(M2): return False
    by1 = {}; by2 = {}
    for g in M1: by1.setdefault(len(g), []).append(g)
    for g in M2: by2.setdefault(len(g), []).append(g)
    if {k: len(v) for k, v in by1.items()} != {k: len(v) for k, v in by2.items()}: return False
    keys = sorted(by1)
    for perms in itertools.product(*[itertools.permutations(by2[k]) for k in keys]):
        psi = {}
        for k, p in zip(keys, perms):
            psi.update(dict(zip(by1[k], p)))
        if is_gluing(psi, d1, d2, dim): return True
    return False

def main():
    mode, N = sys.argv[1], int(sys.argv[2])
    if mode == 'scalar': vals = [(v,) for v in range(1, N + 1)]; dim = 1
    else: vals = [(a, b) for a in range(N + 1) for b in range(N + 1) if (a, b) != (0, 0)]; dim = 2
    pc = {n: list(set_partitions(list(range(n)))) for n in range(2, 7)}
    classes = []; tested = 0; ok = 0; bad = []
    for n in (5, 6):
        for W in itertools.combinations_with_replacement(vals, n):
            ys = set()
            for p in pc[n]:
                if any(len(c) < 2 for c in p) or n - len(p) != 3: continue
                ys.add(tuple(sorted(vsum([W[i] for i in c], dim) for c in p)))
            for y in ys:
                res = analyse(W, y, dim, pc)
                if res is None: continue
                reals, M, elems, fams = res
                if len(reals) < 2: continue
                P = build_poset(W, elems); inv = invariant(P)
                data = (M, set(reals), fams)
                for c in classes:
                    if c['inv'] == inv and isomorphic(P, c['P']):
                        tested += 1
                        if find_gluing(data, c['data'], dim): ok += 1
                        else: bad.append(((W, y), c['rep']))
                        break
                else:
                    classes.append({'inv': inv, 'P': P, 'data': data, 'rep': (W, y)})
    print('mode', mode, N, 'classes with rho>=2:', len(classes))
    print('intervals compared with their class representative:', tested, 'local gluing found:', ok, 'missing:', len(bad))
    for b in bad[:10]: print('MISSING', b)

if __name__ == '__main__':
    main()
