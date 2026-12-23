"""Independent check of the arithmetic of ANS-366 Sections 2-3.

For reduced sum-free presentations (W,y), realizations R,S (R=S allowed), distinct triple
classes g in R, g' in S of shapes T2 (uuv) or T3a (uuu) sharing a pair k of their
expansions, put f=R-g+a, h=S-g'+b with eps(g)={k,a}, eps(g')={k,b}; check [f] != [h].
Values: positive integers <= N, or vectors in N^2 encoded as 100*x+y (coordinates <=C).
usage: python3 check366.py int N  |  python3 check366.py vec C
"""
import sys
from itertools import combinations_with_replacement
from collections import Counter
from multiprocessing import Pool
from core import set_partitions_min2, all_partitions_any, submultisets, msub


def eps(g):
    c = Counter(g)
    if len(c) == 1:
        u = g[0]
        return [(u, u), (u, u)]
    if len(c) == 2:
        (u, mu), (v, mv) = sorted(c.items(), key=lambda t: -t[1])
        if mu == 2:
            return [(u, u), tuple(sorted((u, v)))]
    return None


def bracket(W, fam):
    cont = Counter(v for g in fam for v in g)
    rest = Counter(W)
    rest.subtract(cont)
    return tuple(sorted(list(rest.elements()) + [sum(g) for g in fam]))


def run(W):
    tested = bad = 0
    out = []
    ys = {tuple(sorted(sum(c) for c in p)) for p in set_partitions_min2(W)}
    for y in ys:
        reals = all_partitions_any(W, y)
        M = set()
        for p in reals:
            for c in p:
                if len(c) >= 2:
                    M |= submultisets(c)
        Ws = set(W)
        if any(sum(g) in Ws for g in M) or any(len(c) == 1 for p in reals for c in p):
            continue
        trip = [(R, g) for R in reals for g in set(R) if len(g) == 3 and eps(g)]
        for R, g in trip:
            for S, g2 in trip:
                if g2 == g:
                    continue
                e1, e2 = eps(g), eps(g2)
                for k in set(e1) & set(e2):
                    a = list(e1); a.remove(k); a = a[0]
                    b = list(e2); b.remove(k); b = b[0]
                    f = list(R); f.remove(g); f.append(a)
                    h = list(S); h.remove(g2); h.append(b)
                    tested += 1
                    if bracket(W, f) == bracket(W, h):
                        bad += 1
                        out.append((W, y, R, S, g, g2, k))
    return tested, bad, out[:3]


if __name__ == '__main__':
    mode, B = sys.argv[1], int(sys.argv[2])
    if mode == 'int':
        vals = range(1, B + 1)
        nmax = 8
    else:
        vals = [100 * x + y for x in range(B + 1) for y in range(B + 1) if (x, y) != (0, 0)]
        nmax = 7
    Ws = [W for n in range(4, nmax + 1) for W in combinations_with_replacement(vals, n)]
    T = Bd = 0
    ex = []
    with Pool(15) as pool:
        for t, b, o in pool.imap_unordered(run, Ws, chunksize=50):
            T += t; Bd += b; ex += o
    print(mode, B, "multisets", len(Ws), "overlapping expanded pairs tested", T, "equivalent f,h:", Bd, ex[:3])
