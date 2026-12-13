"""Find an RAO of S_{a,3} (rao.make), then INDEPENDENTLY re-verify its two axioms on every rooted state
reached, and count the falling chains of the induced CL-labelling; this count must equal |mu(0^,1^)| = |nu(a,3)|."""
import sys, smodel
from functools import lru_cache
from rao import make
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
rao, stats, E, rk, cov = make(a)
bot, top = smodel.D(0,0,0), smodel.U(a)
assert rao(bot, frozenset()) is not None
# independent structures (recomputed, not shared): strict order via smodel.leq directly
def lt(x, y): return x != y and smodel.leq(x, y)
covers = {x: [y for y in E if rk[y] == rk[x]+1 and lt(x, y)] for x in E}
# gradedness: every strict relation x<y refines into covers
for x in E:
    for y in E:
        if lt(x, y): assert rk[y] > rk[x] and any(z == y or lt(z, y) for z in covers[x])
def order_at(x, F):
    o = rao(x, F)
    if o == (): # short interval: any order with F first
        o = tuple(sorted([z for z in covers[x] if z in F]) + sorted([z for z in covers[x] if z not in F]))
    assert sorted(o) == sorted(covers[x]), 'not a permutation of the atoms'
    nF = len([z for z in covers[x] if z in F])
    assert all(z in F for z in o[:nF]), 'F not first'
    return o
checked = set()
@lru_cache(None)
def falling(x, F):
    """number of maximal chains x -> top that are falling, given that x was entered with first-set F"""
    if x == top: return 1
    o = order_at(x, F)
    tot = 0
    for j, aj in enumerate(o):
        Fj = frozenset(z for z in covers[aj] if any(lt(o[i], z) for i in range(j)))
        # axiom (ii)
        if (x, F, j) not in checked:
            for i in range(j):
                for y in E:
                    if lt(o[i], y) and lt(aj, y):
                        assert any(z == y or lt(z, y) for z in Fj), 'axiom (ii) fails'
            checked.add((x, F, j))
        if aj in F or x == bot:
            pass
        if aj in F: tot += falling(aj, Fj)
        else: falling(aj, Fj)   # still visit to verify axioms everywhere
    return tot
tot = 0
o = order_at(bot, frozenset())
for j, aj in enumerate(o):
    Fj = frozenset(z for z in covers[aj] if any(lt(o[i], z) for i in range(j)))
    for i in range(j):
        for y in E:
            if lt(o[i], y) and lt(aj, y): assert any(z == y or lt(z, y) for z in Fj)
    tot += falling(aj, Fj)
print('a', a, 'RAO verified on', len(checked), 'rooted steps; falling chains =', tot)
