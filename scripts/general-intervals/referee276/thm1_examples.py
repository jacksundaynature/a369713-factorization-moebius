"""Theorem 1 of ANS-276 on the paper's examples: standard vs nonstandard realizations,
size of the standard-family quotient, the element Z_A, and rho before/after.
Usage: python3 thm1_examples.py [9.8|9.16|9.20|26|6.1] [nosize]"""
import sys
from collections import Counter
from ref276 import Pair, replace, key, msub, families_in, groups_M, c1, c2, Gof
from itertools import product

enc = lambda a, b: 1000 * a + b
EX = {
    '9.8': ((38, 38, 40, 43, 70, 76, 77, 114, 116, 116, 116, 118, 119, 155),
            (154, 194, 234, 306, 348), [(116, 3, None)]),
    '9.16': ((10, 11, 40, 40, 40, 42) + (119,) * 4 + (160, 160, 198) + (317,) * 3 + (504, 505),
             (476, 518, 596, 596, 951), [(317, 3, None), (119, 4, None)]),
    '9.20': ((376,) * 3 + (636,) * 2 + (1678,) * 2 + (2127, 2520) + (3344,) * 2 + (3346,) + (3551,) * 2
             + (5028, 5034, 7572) + (8166,) * 4 + (9230,) * 3 + (9432,) * 4 + (12546, 17562),
             (17598, 24288, 28049, 28672, 31026, 43730), [(8166, 3, 3551), (9432, 3, 376)]),
    '26': ((56, 56, 59, 116, 166, 166, 166, 236, 236, 285, 287, 462, 462) + (802,) * 4 + (908, 908)
           + (1026,) * 4 + (1477, 1714, 1826),
           (1828, 2405, 2572, 2743, 3364, 3986), [(1026, 3, 908), (802, 3, 166)]),
    '6.1': (tuple([enc(1, 0)] * 4 + [enc(0, 1)] * 2 + [enc(0, 2)] * 2 + [enc(0, 3)]),
            (enc(3, 1), enc(0, 4), enc(1, 4)), [(enc(1, 0), 3, enc(0, 1))]),
}


def standardize(R, groups):
    R = list(R)
    for (u, k, v) in groups:
        G = Gof(u, k, v)
        R.remove(G)
        R += [key((u, u)), Gof(u, k - 1, v)]
    return key(R)


name = sys.argv[1]
nosize = len(sys.argv) > 2
W, y, gs = EX[name]
P = Pair(W, y)
print(name, 'blocks', len(W), 'reduced', P.reduced, 'sumfree', P.sumfree, 'rho', P.rho, '|M|', len(P.M))
for g in gs:
    print('  group', g, 'C1', c1(P, *g), 'C2', c2(P, *g))
if not nosize:
    print('  |[W,y]| =', P.size())
subsets = [[i] for i in range(len(gs))] + ([list(range(len(gs)))] if len(gs) > 1 else [])
for S in subsets:
    sel = [gs[i] for i in S]
    W2, y2 = replace(W, y, sel)
    P2 = Pair(W2, y2)
    std = {standardize(R, sel) for R in P.reals}
    nonstd = [R for R in P2.reals if R not in std]
    line = f'  S={S} blocks {len(W2)} rho {P2.rho} standard {len(std & set(P2.reals))} nonstandard {len(nonstd)} sumfree {P2.sumfree} reduced {P2.reduced}'
    print(line)
    if not nosize:
        # standard-family quotient: brackets (in W2) of families packing into standard realizations
        Dstd = set()
        for R in std:
            per = [sorted(families_in(c)) for c in R if len(c) >= 2]
            for combo in product(*per):
                fam = []
                for f in combo:
                    fam += list(f)
                Dstd.add(key(fam))
        Bstd = {P2.bracket(z) for z in Dstd}
        print('    |[W_S,y_S]| =', P2.size(), ' standard quotient =', len(Bstd), ' (= |[W,y]|?)', len(Bstd) == P.size())
        specials = Counter()
        for (u, k, v) in sel:
            specials[2 * u] += 1
            specials[u * (k - 1) + (v or 0)] += 1
        for R in nonstd:
            for A in R:
                if sum(A) in specials and A not in P.M:
                    ZA = key(list(msub(W2, A)) + [sum(A)])
                    print('    nonstandard special class', A, 'in M:', False, ' Z_A in standard image:', ZA in Bstd,
                          ' Z_A in interval:', ZA in P2.elements())
