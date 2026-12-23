"""Direct test of R1 (and of 'lifts <=> preserves marks') on all reduced sum-free
rank-four presentations with integer values in [1, N] (gcd 1), 5..8 blocks.

usage: python3 r1test.py N [LIMIT]
For each isomorphism class of intervals a reference presentation X0 (not value-injective
if possible) is chosen; for every member X all isomorphisms X0 -> X (up to LIMIT) are
enumerated, and for each we record (preserves marks, lifts).  R1 fails iff some
isomorphism preserves marks but does not lift.  Testing all X0 -> X suffices for all
X -> Y, see review351.md.
"""
import sys, time, os
RANK = int(os.environ.get('RANK', '4'))
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import defaultdict
from multiprocessing import Pool
from core import Pres, set_partitions_min2, isomorphisms, lift, marks, preserves_marks


def pres_of_W(W):
    k = len(W) - RANK
    ys = set()
    for p in set_partitions_min2(W):
        if len(p) == k:
            ys.add(tuple(sorted(sum(c) for c in p)))
    out = []
    for y in sorted(ys):
        A = Pres(W, y)
        if A.ok:
            out.append((W, y, A.inv, A.value_injective, len(A.reals)))
    return out


def test_chunk(args):
    ref, members, LIMIT = args
    X0 = Pres(*ref)
    m0 = marks(X0)
    res = dict(pairs=0, isos=0, mp=0, lifts=0, r1_fail=[], nec_fail=[], truncated=0,
               noniso=[], vi_skip=0, nomarks_pairs=0, noliftiso_pairs=[])
    for (W, y) in members:
        X = Pres(W, y)
        if X0.value_injective and X.value_injective:
            # both diagrams are the intervals; any isomorphism lifts; no marks
            res['vi_skip'] += 1
            continue
        mX = marks(X)
        n = 0
        anylift = False
        for beta in isomorphisms(X0, X, limit=LIMIT):
            n += 1
            mp = preserves_marks(X0, X, beta, m0, mX)
            lf = lift(X0, X, beta) is not None
            res['isos'] += 1
            res['mp'] += mp
            res['lifts'] += lf
            anylift |= lf
            if mp and not lf:
                res['r1_fail'].append((W, y, beta))
            if lf and not mp:
                res['nec_fail'].append((W, y, beta))
        if n == 0:
            res['noniso'].append((W, y))
            continue
        if n >= LIMIT:
            res['truncated'] += 1
        if not anylift:
            res['noliftiso_pairs'].append((W, y))
        res['pairs'] += 1
    return ref, res


def main():
    N = int(sys.argv[1])
    LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    t0 = time.time()
    Ws = []
    for n in range(RANK + 1, 2 * RANK + 1):
        for W in combinations_with_replacement(range(1, N + 1), n):
            if reduce(gcd, W) == 1:
                Ws.append(W)
    with Pool(15) as pool:
        lists = pool.map(pres_of_W, Ws, chunksize=20)
    allp = [p for l in lists for p in l]
    print(f"N={N}: {len(allp)} reduced sum-free rank-{RANK} presentations "
          f"({sum(1 for p in allp if not p[3])} not value-injective) in {time.time()-t0:.1f}s")
    groups = defaultdict(list)
    for W, y, inv, vi, rho in allp:
        groups[inv].append((W, y, vi))
    print(f"{len(groups)} invariant groups")
    # build tasks; process in rounds to handle groups with several classes
    # groups consisting only of value-injective presentations need no test
    allvi = sum(len(m) for m in groups.values() if all(x[2] for x in m))
    print(f"skipping {allvi} presentations in purely value-injective groups")
    pending = {inv: mem for inv, mem in groups.items() if not all(x[2] for x in mem)}
    total = defaultdict(int)
    fails, necf, nolift = [], [], []
    classes = 0
    rounds = 0
    while pending:
        rounds += 1
        tasks = []
        refs = {}
        for inv, mem in pending.items():
            nonvi = [m for m in mem if not m[2]]
            ref = (nonvi[0] if nonvi else mem[0])[:2]
            refs[ref] = inv
            mm = [m[:2] for m in mem]
            CH = 150
            for i in range(0, len(mm), CH):
                tasks.append((ref, mm[i:i + CH], LIMIT))
        classes += len(refs)
        newpending = defaultdict(list)
        with Pool(15) as pool:
            for ref, res in pool.imap_unordered(test_chunk, tasks):
                for k in ('pairs', 'isos', 'mp', 'lifts', 'truncated', 'vi_skip'):
                    total[k] += res[k]
                fails += res['r1_fail']
                necf += res['nec_fail']
                nolift += res['noliftiso_pairs']
                inv = refs[ref]
                vi_of = {m[:2]: m[2] for m in pending[inv]}
                for wy in res['noniso']:
                    newpending[inv].append(wy + (vi_of[wy],))
        pending = dict(newpending)
    print(f"isomorphism classes of intervals: {classes} (rounds {rounds})")
    print("totals:", dict(total))
    print("R1 failures (preserves marks, no lift):", len(fails))
    for f in fails[:10]:
        print("  ", f[:2])
    print("necessity failures (lifts, moves a mark):", len(necf))
    print("members with no lifting isomorphism from the reference:", len(nolift), nolift[:5])
    print(f"time {time.time()-t0:.1f}s")


if __name__ == '__main__':
    main()
