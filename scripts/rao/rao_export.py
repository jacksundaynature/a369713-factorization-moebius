"""Export the RAO certificate of S_{a,3}: for every rooted state reached, (x, F) -> ordered atoms.
Elements are written as [[ [r,c],... ], f]."""
import sys, json, smodel
from rao import make
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
rao, stats, E, rk, cov = make(a)
bot = smodel.D(0,0,0)
rao(bot, frozenset())
def lt(x, y): return x != y and smodel.leq(x, y)
def enc(x): return [[list(b) for b in x[0]], x[1]]
out = []; seen = set(); stack = [(bot, frozenset())]
while stack:
    x, F = stack.pop()
    if (x, F) in seen: continue
    seen.add((x, F))
    o = rao(x, F)
    if o == (): o = tuple(sorted([z for z in cov[x] if z in F]) + sorted([z for z in cov[x] if z not in F]))
    out.append({'x': enc(x), 'F': sorted(enc(t) for t in F), 'order': [enc(t) for t in o]})
    for j, aj in enumerate(o):
        stack.append((aj, frozenset(z for z in cov[aj] if any(lt(o[i], z) for i in range(j)))))
json.dump({'a': a, 'bottom': enc(bot), 'top': enc(smodel.U(a)), 'states': out}, open('rao_cert_%d.json' % a, 'w'))
print('states', len(out))
