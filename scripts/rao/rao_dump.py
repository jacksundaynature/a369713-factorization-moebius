import sys, smodel
from rao import make
sys.setrecursionlimit(100000)
a = int(sys.argv[1]); depth = int(sys.argv[2])
rao, stats, E, rk, cov = make(a)
bot = smodel.D(0,0,0)
rao(bot, frozenset())
def lt(x, y): return x != y and smodel.leq(x, y)
seen = set()
def walk(x, F, d, path):
    o = rao(x, F)
    if not o or d > depth: return
    key = (x, F)
    if key in seen: return
    seen.add(key)
    print('  '*d + smodel.name(x), 'F=' + ','.join(sorted(smodel.name(t) for t in F)), ' order:', ' < '.join(smodel.name(t) for t in o))
    for j, aj in enumerate(o):
        Fj = frozenset(z for z in cov[aj] if any(lt(o[i], z) for i in range(j)))
        walk(aj, Fj, d+1, path+[aj])
walk(bot, frozenset(), 0, [])
