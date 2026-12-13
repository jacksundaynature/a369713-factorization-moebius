"""Search for a recursive atom ordering (Bjorner-Wachs) of the bounded poset S_{a,3} (0^ = D(0,0,0), 1^ = U(a)).
rao(x, F): does [x, 1^] admit an RAO whose first atoms are exactly the set F (in some order)?"""
import sys, itertools, smodel
from functools import lru_cache
sys.setrecursionlimit(100000)

def build(a):
    E = smodel.elements(a)
    rk = {x: smodel.rank(x, a) for x in E}
    up = {x: frozenset(y for y in E if y != x and smodel.leq(x, y)) for x in E}
    cov = {x: [y for y in up[x] if rk[y] == rk[x]+1] for x in E}
    return E, rk, up, cov

def make(a, order_key=None):
    E, rk, up, cov = build(a)
    top = smodel.U(a)
    for x in E:
        for y in up[x]: assert rk[y] > rk[x]
    stats = {'calls': 0}
    @lru_cache(None)
    def rao(x, F):
        stats['calls'] += 1
        if rk[top] - rk[x] <= 2:   # length <= 2: any order works? length 2 interval: atoms are an antichain, (ii) holds trivially (y must be top, z=top)
            return ()
        atoms = sorted(cov[x], key=order_key) if order_key else sorted(cov[x])
        Fl = [z for z in atoms if z in F]; Rl = [z for z in atoms if z not in F]
        # backtracking over permutations: first F then rest
        def ok_extend(prefix, aj):
            Fj = frozenset(z for z in cov[aj] if any(z in up[ai] for ai in prefix))
            # condition (ii)
            for ai in prefix:
                common = up[ai] & up[aj]
                for y in common:
                    if not any((z == y or y in up[z]) for z in Fj):
                        return None
            sub = rao(aj, Fj)
            if sub is None: return None
            return Fj
        def bt(prefix, remF, remR):
            if not remF and not remR: return tuple(prefix)
            pool = remF if remF else remR
            for aj in pool:
                if ok_extend(prefix, aj) is not None:
                    nf = [t for t in remF if t != aj]; nr = [t for t in remR if t != aj] if not remF else remR
                    res = bt(prefix+[aj], nf, nr)
                    if res is not None: return res
            return None
        return bt([], Fl, Rl)
    return rao, stats, E, rk, cov

if __name__ == '__main__':
    a = int(sys.argv[1])
    rao, stats, E, rk, cov = make(a)
    bot = smodel.D(0, 0, 0)
    res = rao(bot, frozenset())
    print('a', a, 'RAO found' if res is not None else 'NO RAO', 'calls', stats['calls'], 'cache', rao.cache_info().currsize)
    if res: print([smodel.name(t) for t in res])
