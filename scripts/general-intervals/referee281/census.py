"""Exhaustive census: reduced sum-free pairs of rank R, values 1..V, block counts in NS.
Groups by interval isomorphism and checks that each interval class has one diagram class.
Also checks the signature multiset on isolated elementary presentations."""
import sys, time; sys.path.insert(0, '.')
from qd import *
from itertools import combinations_with_replacement
from collections import Counter, defaultdict

R = int(sys.argv[1]); V = int(sys.argv[2]); NS = [int(a) for a in sys.argv[3].split(',')]
t0 = time.time()

def partitions_k(cnt, k):
    """yield multisets of class sums for partitions of Counter cnt into k classes, each of size>=2"""
    out = set()
    def rec(rem, k, acc):
        tot = sum(rem.values())
        if k == 0:
            if tot == 0: out.add(tuple(sorted(acc)))
            return
        if tot < 2 * k: return
        m = min(rem); rest = msub(rem, (m,))
        for s in submultisets(rest, 1):
            if tot - 1 - len(s) < 2 * (k - 1): continue
            if k == 1 and len(s) != tot - 1: continue
            rec(msub(rem, (m,) + s), k - 1, acc + [m + sum(s)])
    rec(cnt, k, [])
    return out

pairs = []
for n in NS:
    k = n - R
    if k < 1 or n > 2 * R: continue
    cnt_n = 0
    for W in combinations_with_replacement(range(1, V + 1), n):
        Ws = set(W)
        for y in partitions_k(Counter(W), k):
            if Ws & set(y): continue
            p = Pair(W, y)
            if not (p.sumfree() and p.reduced()): continue
            pairs.append(p); cnt_n += 1
    print(f'n={n}: reduced sum-free pairs {cnt_n}  t={time.time()-t0:.1f}s', flush=True)
print('total pairs', len(pairs), flush=True)

CHECKBIJ = int(sys.argv[4]) if len(sys.argv) > 4 else 0
NBIJ = [0]
for p in pairs:
    p.build(order=False)
    if len(p.D) != len(p.I) or CHECKBIJ:
        p.build_order()
    p.ig = p.interval_graph(); p.iinv = invariant(p.ig)
    p.nD = len(p.D)
    if len(p.D) == len(p.I):
        if CHECKBIJ:
            cov = {(p.pi[a], p.pi[b]) for a, b in p.Dcov}
            assert cov == set(p.Icov), 'pi bijective but not order iso'
            NBIJ[0] += 1
        p.D = [None] * len(p.D); p.M = None; p.branch = None; p.Dbelow = None; p.Dcov = None
print(f'bijective pi verified to be an order isomorphism D->I in {NBIJ[0]} pairs');print(f'built all  t={time.time()-t0:.1f}s', flush=True)

# interval classes
buckets = defaultdict(list)  # inv -> list of class ids
classes = []  # list of lists of pairs
isotests = 0
for p in pairs:
    found = None
    for cid in buckets[p.iinv]:
        isotests += 1
        if iso(classes[cid][0].ig, p.ig) is not None:
            found = cid; break
    if found is None:
        found = len(classes); classes.append([]); buckets[p.iinv].append(found)
    classes[found].append(p)
print(f'interval classes {len(classes)} (interval iso tests {isotests})  t={time.time()-t0:.1f}s', flush=True)

# diagram classes within each interval class
qtests = 0; bad = []; nontriv = 0; shortcut = 0; total_q = 0
for cl in classes:
    reps = []  # (inv, graph)
    allbij = all(q.nD == len(q.I) for q in cl)
    for p in cl:
        if allbij:
            # value-injective-like: pi bijective; verify pi is an order iso (covers map onto covers)
            if CHECKBIJ and p.Dcov is not None:
                cov = {(p.pi[a], p.pi[b]) for a, b in p.Dcov}
                assert cov == set(p.Icov), 'pi bijective but not order iso'
            shortcut += 1
            if not reps: reps.append(None)
            continue
        g = p.diagram_graph(); inv = invariant(g)
        hit = False
        for (iv, h) in reps:
            if iv == inv:
                qtests += 1
                if iso(h, g) is not None:
                    hit = True; break
        if not hit:
            reps.append((inv, g))
    total_q += len(reps)
    if len(reps) > 1:
        bad.append(cl)
    if len(cl) > 1: nontriv += 1
print(f'diagram classes {total_q}; interval classes with >1 member {nontriv}; diagram iso tests {qtests}; pairs handled by bijective shortcut {shortcut}', flush=True)
print('interval classes containing two diagram classes:', len(bad))
for cl in bad:
    print('  CLASS:', [(p.W, p.y, len(p.reals), len(p.D)) for p in cl])

# stats
nvi = sum(1 for p in pairs if len(p.D) != len(p.I))
n3 = sum(1 for p in pairs if len(p.reals) >= 3)
nprop = 0
for p in pairs:
    fib = Counter(p.pi); top = p.I.index(p.y)
    if any(m > 1 and z != top for z, m in fib.items()): nprop += 1
print(f'pairs with pi not injective {nvi}; with >=3 realizations {n3}; with a proper multiple fibre {nprop}; max realizations {max(len(p.reals) for p in pairs)}')

# signature check
iso_el = 0; sigclasses = defaultdict(set); clsof = {}
for p in pairs:
    p.iso_ = isolated(p)
    p.el_ = p.iso_ and all(elementary_sig(Rr) is not None for Rr in p.reals)
for cid, cl in enumerate(classes):
    for p in cl:
        if not p.iso_: continue
        sigs = [elementary_sig(Rr) for Rr in p.reals]
        if any(s is None for s in sigs): continue
        iso_el += 1
        sigclasses[cid].add(tuple(sorted(sigs)))
badsig = {c: s for c, s in sigclasses.items() if len(s) > 1}
print(f'isolated elementary presentations {iso_el} in {len(sigclasses)} interval classes; classes with >1 signature multiset: {len(badsig)}')
for c, s in badsig.items(): print('  ', c, s)
multi_el = sum(1 for c, s in sigclasses.items() if any(len(classes[c][0].reals) > 1 for _ in [0]))
print(f'  of these classes, with >=2 realizations: {sum(1 for c in sigclasses if len(classes[c][0].reals)>1)}; classes containing >=2 distinct isolated elementary pairs: {sum(1 for c in sigclasses if sum(1 for p in classes[c] if p.el_)>1)}')
# isolated (not nec. elementary) presentations: Q iso implied? check rank>=3 claim: classes where an isolated pair coexists with a non-isolated one
mixed = sum(1 for cl in classes if any(p.iso_ for p in cl) and not all(p.iso_ for p in cl))
print(f'interval classes mixing isolated and non-isolated presentations: {mixed}')
print(f'done t={time.time()-t0:.1f}s')
