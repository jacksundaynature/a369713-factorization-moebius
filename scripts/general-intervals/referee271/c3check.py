"""Proposition 1 / (C3) check: values 1..VMAX, |W|<=NMAX, |y|<=YMAX, sum-free intervals.
For all (u,k,eps,v) with (C1),(C2), test (C3). Usage: python3 c3check.py VMAX NMAX YMAX"""
import sys
from collections import Counter
from itertools import combinations_with_replacement
from core import realizations, groups_M, is_sumfree, is_reduced, submultisets, key, contains


def coarsenings(W, ymax):
    states = {()}
    for x in W:
        new = set()
        for s in states:
            l = list(s)
            for i in range(len(l)):
                t = l[:]
                t[i] += x
                new.add(tuple(sorted(t)))
            if len(l) < ymax:
                new.add(tuple(sorted(l + [x])))
        states = new
    return states


def typeG_set(G, u, v, eps):
    uv = key((u, v)) if eps else None
    return {g for g in submultisets(G) if len(g) >= 2 and g != uv}


def separated_part(M, TG):
    sT = {sum(g) for g in TG if g in M}
    sO = {sum(h) for h in M if h not in TG}
    return not (sT & sO)


def main(VMAX, NMAX, YMAX):
    st = Counter()
    fails = []
    for n in range(2, NMAX + 1):
        for W in combinations_with_replacement(range(1, VMAX + 1), n):
            cW = Counter(W)
            if max(cW.values()) < 3:
                continue
            for y in coarsenings(W, YMAX):
                cands = []
                for u in cW:
                    for kk in (3, 4):
                        if cW[u] < kk:
                            continue
                        for eps in (0, 1):
                            vs = [None] if eps == 0 else [v for v in cW if v != u]
                            for v in vs:
                                G = key([u] * kk + ([v] if eps else []))
                                if sum(G) in y:
                                    cands.append((u, kk, eps, v, G))
                if not cands:
                    continue
                reals = realizations(W, y, 0)
                M = groups_M(reals)
                if not is_sumfree(W, M, 0):
                    continue
                red = is_reduced(W, y, reals, 0)
                st['sumfree_intervals_with_candidate'] += 1
                for (u, kk, eps, v, G) in cands:
                    st['candidates'] += 1
                    # (C1)
                    c1 = True
                    for R in reals:
                        cR = Counter(R)
                        if cR[G] < 1:
                            c1 = False
                            break
                        cR[G] -= 1
                        if any(cl.count(u) > 1 for cl in cR.elements()):
                            c1 = False
                            break
                    if not c1:
                        continue
                    TG = typeG_set(G, u, v, eps)
                    if not separated_part(M, TG):
                        continue
                    b = sum(G)
                    st['C1_C2'] += 1
                    if red:
                        st['C1_C2_reduced'] += 1
                    if len(reals) > 1:
                        st['C1_C2_multi_real'] += 1
                    if Counter(y)[b] >= 2:
                        st['C1_C2_b_repeated_in_y'] += 1
                    W2 = key(list(W) + [u])
                    cy = Counter(y)
                    cy[b] -= 1
                    y2 = key(list(cy.elements()) + [2 * u, b - u])
                    reals2 = realizations(W2, y2, 0)
                    M2 = groups_M(reals2)
                    A = key([u, u])
                    B = key([u] * (kk - 1) + ([v] if eps else []))
                    c3 = True
                    for R in reals2:
                        cR = Counter(R)
                        need = Counter([A, B])
                        if any(cR[x] < m for x, m in need.items()):
                            c3 = False
                            break
                        cR.subtract(need)
                        if any(cl.count(u) > 1 for cl in cR.elements()):
                            c3 = False
                            break
                    if c3 and not separated_part(M2, TG):
                        c3 = False
                    if c3:
                        st['C3_true'] += 1
                    else:
                        st['C3_false'] += 1
                        m = len(y) - 1
                        r = cW[u] - kk
                        fails.append((W, y, u, kk, eps, v, m >= kk + r + 1))
    for kx in sorted(st):
        print(f"{kx}: {st[kx]}")
    print("C3 failures:", len(fails))
    for f in fails[:20]:
        print("  ", f)


if __name__ == "__main__":
    main(*map(int, sys.argv[1:4]))
