"""Generic recursive-atom-ordering search on a bounded graded poset built by poset.py (multiset partitions)."""
import sys
from functools import lru_cache
from poset import multiset_partitions, leq_V, in_S
sys.setrecursionlimit(100000)

def generic_rao(E, leq, rkf, bot, top):
    rk = {x: rkf(x) for x in E}
    up = {x: frozenset(y for y in E if y != x and leq(x, y)) for x in E}
    cov = {x: [y for y in up[x] if rk[y] == rk[x]+1] for x in E}
    # gradedness check
    for x in E:
        for y in up[x]:
            if not any(z == y or y in up[z] for z in cov[x]):
                raise ValueError('not graded?')
    @lru_cache(None)
    def rao(x, F):
        if rk[top] - rk[x] <= 2: return ()
        atoms = sorted(cov[x])
        Fl = [z for z in atoms if z in F]; Rl = [z for z in atoms if z not in F]
        def ext(prefix, aj):
            Fj = frozenset(z for z in cov[aj] if any(z in up[ai] for ai in prefix))
            for ai in prefix:
                for y in up[ai] & up[aj]:
                    if not any(z == y or y in up[z] for z in Fj): return None
            return Fj if rao(aj, Fj) is not None else None
        def bt(prefix, remF, remR):
            if not remF and not remR: return tuple(prefix)
            pool = remF if remF else remR
            for aj in pool:
                if ext(prefix, aj) is not None:
                    if remF: res = bt(prefix+[aj], [t for t in remF if t != aj], remR)
                    else: res = bt(prefix+[aj], remF, [t for t in remR if t != aj])
                    if res is not None: return res
            return None
        return bt([], Fl, Rl)
    return rao(bot, frozenset())

if __name__ == '__main__':
    a, b, sup = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == 'S'
    E = multiset_partitions(a, b)
    if sup: E = [x for x in E if in_S(x)]
    bot = tuple(sorted([(1, 0)]*a + [(0, 1)]*b)); top = ((a, b),)
    r = generic_rao(E, leq_V, lambda x: a+b-len(x), bot, top)
    print(a, b, 'S' if sup else 'V', len(E), 'RAO' if r is not None else 'NO RAO')
