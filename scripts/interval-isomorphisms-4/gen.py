"""Targeted family for REQ-265 (1): connected x (2..NB blocks, <= C colours, mass in [M0,M1]) that contain a block of
shape in X = {(3),(4),(5),(2,1),(3,1),(4,1)} sharing a nonunit monomial with another block, |[0,x]| <= SMAX.
Writes a pickle list of canonical block tuples."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from itertools import combinations_with_replacement, product
from rules import canon
from lib import nonunit_parts
C, NB, M0, M1, SMAX = map(int, sys.argv[1:6]); out = sys.argv[6]; ALL = len(sys.argv) > 7
X = {(3,), (4,), (5,), (2, 1), (3, 1), (4, 1)}
def shape(b): return tuple(sorted((e for e in b if e), reverse=True))
def meet(a, b): return sum(min(p, q) for p, q in zip(a, b))
monos = sorted([m for m in product(range(M1 + 1), repeat=C) if 2 <= sum(m) <= M1 - 2], key=lambda m: (sum(m), m))
def connected(bl):
    n = len(bl); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j not in seen and meet(bl[i], bl[j]) >= 2: seen.add(j); st.append(j)
    return len(seen) == n
def gen(nb, start, budget):
    if nb == 0: yield (); return
    for i in range(start, len(monos)):
        m = monos[i]
        if sum(m) * nb > budget: continue
        for rest in gen(nb - 1, i, budget - sum(m)): yield (m,) + rest
def size_le(bl, cap):
    S = {()}
    for b in sorted(bl, key=sum, reverse=True):
        S = {tuple(sorted(s + p)) for s in S for p in nonunit_parts(b)}
        if len(S) > cap: return None
    return len(S)
t0 = time.time(); seen = set(); res = []
for nb in range(1, NB + 1):
    for bl in gen(nb, 0, M1):
        if not M0 <= sum(map(sum, bl)) <= M1: continue
        if any(all(b[c] == 0 for b in bl) for c in range(C)): continue
        if not ALL and not any(shape(bl[i]) in X and any(meet(bl[i], bl[j]) >= 2 for j in range(nb) if j != i)
                   for i in range(nb)): continue
        if not connected(bl): continue
        key = canon(list(bl))
        if key in seen: continue
        seen.add(key)
        s = size_le(list(key), SMAX)
        if s is not None: res.append((s, key))
print('C', C, 'NB', NB, 'mass', M0, M1, 'kept', len(res), 'of', len(seen), '%.1fs' % (time.time() - t0))
pickle.dump(res, open(out, 'wb'))
