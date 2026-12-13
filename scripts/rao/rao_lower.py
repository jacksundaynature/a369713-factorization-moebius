"""For the RAO found by rao.make, count falling chains of the induced CL-labelling from 0^ to EVERY element x,
and compare with dim K(x) (top homology of (0^,x)) from the Whitney recursion over GF(p)."""
import sys, smodel
from collections import defaultdict
from rao import make
from whitney import Whitney
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
rao, stats, E, rk, cov = make(a)
bot = smodel.D(0,0,0); top = smodel.U(a)
rao(bot, frozenset())
def lt(x, y): return x != y and smodel.leq(x, y)
def order_at(x, F):
    o = rao(x, F)
    if o == (): o = tuple(sorted([z for z in cov[x] if z in F]) + sorted([z for z in cov[x] if z not in F]))
    return o
# forward DP over rooted states: count[(x,F)] = number of falling chains 0^ -> x arriving with first-set F
# a chain is falling iff every step after the first goes to an atom in the current F.
cnt = defaultdict(int)
frontier = defaultdict(int)
o = order_at(bot, frozenset())
for j, aj in enumerate(o):
    Fj = frozenset(z for z in cov[aj] if any(lt(o[i], z) for i in range(j)))
    frontier[(aj, Fj)] += 1
falling_to = defaultdict(int)
while frontier:
    new = defaultdict(int)
    for (x, F), c in frontier.items():
        falling_to[x] += c
        if x == top: continue
        oo = order_at(x, F)
        for j, aj in enumerate(oo):
            if aj not in F: continue
            Fj = frozenset(z for z in cov[aj] if any(lt(oo[i], z) for i in range(j)))
            new[(aj, Fj)] += c
    frontier = new
W = Whitney(a, 32003)
bad = [(smodel.name(x), falling_to.get(x, 0), W.dimK(x)) for x in E if rk[x] >= 1 and falling_to.get(x, 0) != W.dimK(x)]
print('a', a, 'elements', len(E), 'mismatches falling-chains vs dim K:', len(bad), bad[:10])
