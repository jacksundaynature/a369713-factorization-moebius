import sys, smodel, ftype
from rao import make
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
rao, stats, E, rk, cov = make(a)
bot = smodel.D(0,0,0)
rao(bot, frozenset())
def lt(x, y): return x != y and smodel.leq(x, y)
def tz(x, y, F):  # descriptor of a cover y of x, type-invariant: type of y plus membership in F
    return (ftype.ltype(y, a), y in F)
table = {}; conflicts = 0; seen = set(); stack = [(bot, frozenset())]
while stack:
    x, F = stack.pop()
    if (x, F) in seen: continue
    seen.add((x, F))
    o = rao(x, F)
    if not o: continue
    key = (ftype.ltype(x, a), tuple(sorted(tz(x, y, F) for y in cov[x])))
    val = tuple(tz(x, y, F) for y in o)
    if key in table and table[key] != val:
        conflicts += 1
        if conflicts <= 3: print("conflict", smodel.name(x), sorted(smodel.name(t) for t in F), [smodel.name(t) for t in o])
    table.setdefault(key, val)
    for j, aj in enumerate(o):
        Fj = frozenset(z for z in cov[aj] if any(lt(o[i], z) for i in range(j)))
        stack.append((aj, Fj))
print('a', a, 'states', len(seen), 'distinct state-types', len(table), 'conflicts', conflicts)
