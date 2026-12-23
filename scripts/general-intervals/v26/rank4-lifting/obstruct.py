"""Test the rank-four obstruction lemma of ANS-351 Section 5 on all reduced sum-free
rank-four presentations (V,s) with integer values in [1,N] (gcd 1).

For each, list every non-simple formal family F of rank 4 (colours = values of V) with
all lower covers in D(V,s) and F not in D(V,s); check it has one of the forms I-IV and
that s has the realizations (13)-(15) claimed.
usage: python3 obstruct.py N
"""
import sys, time
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
from multiprocessing import Pool
from core import Pres, set_partitions_min2, upper_covers, lower_covers, rank, content, msub


def atoms_of(F):
    s = set()
    for g in F:
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                s.add((g[i], g[j]))
    return s


def classify(F, V, reals):
    C = content(F)
    sizes = sorted(len(g) for g in F)
    R = set(reals)
    if len(atoms_of(F)) == 1:
        return 'I', True
    if sizes == [3, 3] and F[0] == F[1] and len(set(F[0])) == 2:
        return 'II', True
    if sizes == [2, 2, 2, 2]:
        types = sorted(set(F))
        if len(types) == 2:
            g1, g2 = types
            common = set(g1) & set(g2)
            for cc in common:
                if tuple(sorted(V)) == msub(C, (cc,)):
                    # (13): F - g1 - g2 + [g1+g2-c]
                    merged = msub(tuple(sorted(g1 + g2)), (cc,))
                    Fl = list(F)
                    Fl.remove(g1); Fl.remove(g2)
                    real = tuple(sorted(Fl + [merged]))
                    return 'III', real in R
    if sizes == [2, 2, 3]:
        trip = [g for g in F if len(g) == 3][0]
        pairs = [g for g in F if len(g) == 2]
        if len(set(trip)) == 1 and pairs[0] == pairs[1]:
            cc = trip[0]
            p = pairs[0]
            if cc in p and p != (cc, cc):
                x = p[0] if p[1] == cc else p[1]
                if tuple(sorted(V)) == msub(C, (cc,)):
                    real = tuple(sorted([tuple(sorted((cc, cc, cc, x))), p]))
                    return 'IV', real in R
                base = msub(C, (cc,))
                extra = Counter(V); extra.subtract(Counter(base))
                if min(extra.values()) >= 0 and sum(extra.values()) == 1:
                    e = [k for k, v in extra.items() if v == 1][0]
                    if x + e == 2 * cc and len({cc, x, e}) == 3:
                        r1 = tuple(sorted([trip, p, tuple(sorted((x, e)))]))
                        r2 = tuple(sorted([(cc, cc), tuple(sorted((cc, x, e))), p]))
                        return 'IVe', (r1 in R and r2 in R)
    return None, False


def run_W(W):
    k = len(W) - 4
    ys = set()
    for p in set_partitions_min2(W):
        if len(p) == k:
            ys.add(tuple(sorted(sum(c) for c in p)))
    out = []
    for y in sorted(ys):
        A = Pres(W, y)
        if not A.ok:
            continue
        D3 = [f for f in A.D if rank(f) == 3]
        cols = set(W)
        cands = set()
        for f in D3:
            for z in upper_covers(f, cols):
                if rank(z) == 4 and len(z) >= 2 and z not in A.D:
                    cands.add(z)
        reals = [tuple(sorted(r)) for r in A.reals]
        for F in cands:
            if lower_covers(F) <= A.D:
                case, ok = classify(F, W, reals)
                out.append((W, y, F, case, ok))
    return out


def main():
    N = int(sys.argv[1])
    t0 = time.time()
    Ws = [W for n in range(5, 9) for W in combinations_with_replacement(range(1, N + 1), n)
          if reduce(gcd, W) == 1]
    with Pool(15) as pool:
        res = pool.map(run_W, Ws, chunksize=20)
    allr = [r for l in res for r in l]
    cnt = Counter(r[3] for r in allr)
    bad = [r for r in allr if r[3] is None]
    noreal = [r for r in allr if r[3] is not None and r[3] != 'I' and r[3] != 'II' and not r[4]]
    print(f"N={N}: obstructing families found: {len(allr)}; by case: {dict(cnt)}")
    print("unclassified:", len(bad))
    for r in bad[:20]:
        print("   ", r[:3])
    print("cases III/IV without the claimed realizations:", len(noreal))
    for r in noreal[:10]:
        print("   ", r[:4])
    print(f"time {time.time()-t0:.1f}s")


if __name__ == '__main__':
    main()
