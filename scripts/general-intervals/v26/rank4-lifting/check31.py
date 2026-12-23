"""Check ANS-351 Sections 2.2 and 3.1 on integer presentations of rank four:
 - a realization of shape T1..T7 is the only realization, except T3=[aa,aabc] with
   b+c=2a, where the realizations are exactly [aa,aabc],[aaaa,bc];
 - a realization whose ideal has one atom is the only realization and the pair is
   value-injective.
usage: python3 check31.py N
"""
import sys
from itertools import combinations_with_replacement, permutations
from math import gcd
from functools import reduce
from collections import Counter
from multiprocessing import Pool
from core import Pres, set_partitions_min2


def shape(f):
    cols = sorted({v for g in f for v in g})
    best = None
    for perm in permutations(range(len(cols))):
        m = dict(zip(cols, perm))
        img = tuple(sorted(tuple(sorted(m[v] for v in g)) for g in f))
        if best is None or img < best:
            best = img
    return best


def P(s):
    return shape(tuple(tuple('abc'.index(ch) for ch in g) for g in s.split(',')))


TS = {P(s): s for s in ['aa,aaab', 'aa,aabb', 'aa,aabc', 'aaa,aab', 'aab,aab', 'aab,aac', 'aab,abb']}


def one_atom(f):
    s = set()
    for g in f:
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                s.add((g[i], g[j]))
    return len(s) == 1


def run(W):
    out = Counter()
    bad = []
    ys = {tuple(sorted(sum(c) for c in p)) for p in set_partitions_min2(W) if len(p) == len(W) - 4}
    for y in ys:
        A = Pres(W, y)
        if not A.ok:
            continue
        shapes = [shape(R) for R in A.reals]
        for R, sh in zip(A.reals, shapes):
            if sh in TS:
                name = TS[sh]
                out[name] += 1
                if len(A.reals) == 1:
                    continue
                if name == 'aa,aabc' and len(A.reals) == 2:
                    other = [x for x in shapes if x != sh]
                    if other == [P('aaaa,bc')]:
                        out['T3-exception'] += 1
                        continue
                bad.append((W, y, A.reals))
            if one_atom(R):
                out['one-atom'] += 1
                if len(A.reals) != 1 or not A.value_injective:
                    bad.append(('one-atom', W, y, A.reals))
    return out, bad


if __name__ == '__main__':
    N = int(sys.argv[1])
    Ws = [W for n in range(5, 9) for W in combinations_with_replacement(range(1, N + 1), n)
          if reduce(gcd, W) == 1]
    tot = Counter()
    bads = []
    with Pool(15) as pool:
        for o, b in pool.imap_unordered(run, Ws, chunksize=30):
            tot.update(o)
            bads += b
    print(f"N={N}:", dict(tot))
    print("violations:", len(bads), bads[:5])
