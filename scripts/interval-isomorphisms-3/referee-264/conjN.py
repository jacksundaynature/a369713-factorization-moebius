"""Referee check of conjecture N (ANS-263) on all factors of mass <= MAXN, from the definition.
factor = connected multiset of >= 2 non-unit monomials, or a single non-unit monomial (any shape, incl. (2,1)).
Also: [0,x] ~ [0,N(x)], R2 confluence (all split orders), R3G soundness on every valid group swap."""
import sys, time
from collections import defaultdict
from itertools import combinations
from lib264 import *

MAXN = int(sys.argv[1]); t0 = time.time()
def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k): yield (k,) + r

facs = set()
for n in range(2, MAXN + 1):
    for lam in partitions(n):
        facs.add(canon([lam]))                     # single block
        if len(lam) == 1 and lam[0] < 4: pass
        E, _, _ = down_set([lam])
        for p in E:
            if len(p) >= 2 and all(deg(b) >= 2 for b in p) and connected(list(p)): facs.add(canon(list(p)))
facs = sorted(facs, key=lambda f: (sum(map(deg, f)), len(f), f))
single = [f for f in facs if len(f) == 1]
print('factors', len(facs), '(multi-block', len(facs) - len(single), '+ single', len(single), ')', '%.1fs' % (time.time() - t0)); sys.stdout.flush()

H = {}; byhash = defaultdict(list)
for f in facs:
    E, dn, up = down_set(list(f)); H[f] = (dn, up)
    byhash[wl_hash(dn, up)].append(f)
rep = {}
for h, fs in byhash.items():
    cl = []
    for f in fs:
        for c in cl:
            if isomorphic(H[c[0]], H[f]): c.append(f); break
        else: cl.append([f])
    for c in cl:
        for f in c: rep[f] = c[0]
cls = defaultdict(list)
for f in facs: cls[rep[f]].append(f)
nontriv = [c for c in cls.values() if len(c) > 1]
print('actual classes', len(cls), 'nontrivial', len(nontriv), '%.1fs' % (time.time() - t0)); sys.stdout.flush()

# conjecture N, direction =>: every isomorphic pair has normal forms joined by a Theorem-I psi
NF = {f: N(list(f)) for f in facs}
changed = [f for f in facs if canon(NF[f]) != f]
bad = []
for c in nontriv:
    for a, b in combinations(c, 2):
        if not find_psi(NF[a], NF[b]): bad.append((a, b))
print('N changes', len(changed), 'factors; isomorphic pairs without psi between normal forms:', len(bad))
for p in bad: print('   BAD', p, NF[p[0]], NF[p[1]])
for c in nontriv: print('   class:', c)
# direction <= (a theorem; checked): pairs in the same WL bucket but non-isomorphic must have no psi; also
# psi between NF of different classes would contradict; test all pairs of different classes with equal N-invariant
def ninv(f):
    M = Mset(pad(NF[f], max(len(b) for b in NF[f])))
    return (len(M), tuple(sorted(deg(m) for m in M)), tuple(sorted(map(deg, NF[f]))))
byinv = defaultdict(list)
for f in facs: byinv[ninv(f)].append(f)
tested = 0; viol = 0
for fs in byinv.values():
    for a, b in combinations(fs, 2):
        if rep[a] == rep[b]: continue
        tested += 1
        try:
            if find_psi(NF[a], NF[b], limit=200000): viol += 1; print('   VIOLATION <=', a, b)
        except RuntimeError: print('   budget', a, b)
print('non-isomorphic pairs with equal normal-form invariant tested for psi:', tested, ' psi found:', viol)

# [0,x] ~ [0,N(x)]
nbad = 0
for f in changed:
    E, dn, up = down_set(NF[f])
    if not isomorphic(H[f], (dn, up)): nbad += 1; print('   N not isomorphic', f, NF[f])
print('[0,x] ~ [0,N(x)] for all', len(changed), 'changed factors; failures:', nbad, '%.1fs' % (time.time() - t0)); sys.stdout.flush()

# R2 confluence: all split orders give the same terminal multiset (also with R2 applied to non-factor x below)
def terminals(bl):
    sp = splittable(bl)
    if not sp: return {canon(bl)}
    out = set()
    for t, u in sp: out |= terminals(split(bl, t, u))
    return out
conf_bad = 0; multi = 0
for f in facs:
    T = terminals(list(f))
    if len(splittable(list(f))) > 1: multi += 1
    if T != {canon(N(list(f), with21=False))}: conf_bad += 1
print('R2 confluence on factors: failures', conf_bad, '(factors with >= 2 splittable blocks:', multi, ')')

# R3G soundness: every valid group swap (|S| >= 1, u<->v incl. a fresh colour) gives an isomorphic interval
def r3g(bl):
    d = len(bl[0]) + 1; bl = pad(bl, d); out = []
    k = len(bl)
    for r in range(1, k):
        for S in combinations(range(k), r):
            Sb = [bl[i] for i in S]; Rb = [bl[i] for i in range(k) if i not in S]
            sh = {m for B in Sb for m in submonos(B, 2) if any(le(m, R) for R in Rb)}
            for u in range(d):
                for v in range(u + 1, d):
                    sw = lambda m: tuple(m[v] if c == u else m[u] if c == v else m[c] for c in range(d))
                    if any(sw(m) != m for m in sh): continue
                    S2 = [sw(B) for B in Sb]
                    sh2 = {m for B in S2 for m in submonos(B, 2) if any(le(m, R) for R in Rb)}
                    if sh2 != sh: continue
                    out.append(S2 + Rb)
    return out
ng = 0; gbad = 0; gnew = 0
for f in facs:
    if len(f) < 2: continue
    for z in r3g(list(f)):
        cz = canon(z)
        if cz == f: continue
        ng += 1
        E, dn, up = down_set(z)
        if not isomorphic(H[f], (dn, up)): gbad += 1; print('   R3G FAIL', f, z)
print('R3G moves changing the type:', ng, ' non-isomorphic results:', gbad, '%.1fs' % (time.time() - t0))
