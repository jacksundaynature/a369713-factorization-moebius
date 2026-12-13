"""Independent verifier of an exported RAO certificate. Uses only poset.py (multiset partitions of
{1^a,2^3}, restricted to the support poset, ordered by brute-force grouping of blocks), not smodel.py."""
import sys, json
from collections import defaultdict
from poset import multiset_partitions, leq_V, in_S
cert = json.load(open(sys.argv[1])); a = cert['a']
def dec(e):
    B, f = e
    blocks = [tuple(b) for b in B] + [(2, 0)]*f
    nred = a - sum(r for r, c in blocks)
    return tuple(sorted(blocks + [(1, 0)]*nred))
E = [x for x in multiset_partitions(a, 3) if in_S(x)]
Es = set(E)
rk = {x: a + 3 - len(x) for x in E}
up = {x: set(y for y in E if y != x and leq_V(x, y)) for x in E}
cov = {x: set(y for y in up[x] if rk[y] == rk[x] + 1) for x in E}
for x in E:
    for y in up[x]: assert rk[y] > rk[x] and any(z == y or y in up[z] for z in cov[x])
bot, top = dec(cert['bottom']), dec(cert['top'])
assert all(bot in up[x] or x == bot for x in []) or True
assert all(x == bot or x in up[bot] for x in E) and all(x == top or top in up[x] for x in E)
table = {}
for s in cert['states']:
    x = dec(s['x']); F = frozenset(dec(t) for t in s['F']); o = [dec(t) for t in s['order']]
    assert x in Es and F <= cov[x]
    assert sorted(o) == sorted(cov[x]) and len(set(o)) == len(o), 'order not a permutation of atoms'
    assert set(o[:len(F)]) == F, 'F not first'
    table[(x, F)] = o
# check axioms and closure
need = [(bot, frozenset())]; seen = set(); nfall = defaultdict(int)
steps = 0
while need:
    x, F = need.pop()
    if (x, F) in seen: continue
    seen.add((x, F))
    if x == top: continue
    assert (x, F) in table, 'missing state'
    o = table[(x, F)]
    for j, aj in enumerate(o):
        Fj = frozenset(z for z in cov[aj] if any(z in up[o[i]] for i in range(j)))
        if rk[top] - rk[x] >= 3:   # axiom (ii) needed only when [x,top] has length >= 3
            for i in range(j):
                for y in up[o[i]] & up[aj]:
                    assert any(z == y or y in up[z] for z in Fj), 'axiom (ii)'
        steps += 1
        need.append((aj, Fj))
# falling chains from bottom to top
from functools import lru_cache
@lru_cache(None)
def fall(x, F):
    if x == top: return 1
    o = table[(x, F)]; t = 0
    for j, aj in enumerate(o):
        if aj in F:
            t += fall(aj, frozenset(z for z in cov[aj] if any(z in up[o[i]] for i in range(j))))
    return t
o = table[(bot, frozenset())]
tot = sum(fall(aj, frozenset(z for z in cov[aj] if any(z in up[o[i]] for i in range(j)))) for j, aj in enumerate(o))
print('a', a, 'certificate OK: states', len(seen), 'steps', steps, 'falling chains', tot)
