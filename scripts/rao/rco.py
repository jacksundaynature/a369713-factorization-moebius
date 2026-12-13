"""Recursive COATOM ordering (= RAO of the dual) for S_{a,3}: search with backtracking, and rule tests."""
import sys, itertools, smodel
from functools import lru_cache
from rao import build
from greedy_rule import cover_type, merged_info
sys.setrecursionlimit(100000)

def dual_data(a):
    E, rk, up, cov = build(a)
    down = {x: frozenset(y for y in E if x in up[y]) for x in E}
    cocov = {x: [y for y in down[x] if rk[y] == rk[x]-1] for x in E}
    return E, rk, down, cocov

def search(a, keyf=None, backtrack=True):
    E, rk, down, cocov = dual_data(a)
    bot = smodel.D(0,0,0)
    stats = {'fail': 0}
    @lru_cache(None)
    def rco(x, F):
        if rk[x] - rk[bot] <= 2: return ()
        co = sorted(cocov[x], key=(lambda y: keyf(y, x)) if keyf else None)
        Fl = [z for z in co if z in F]; Rl = [z for z in co if z not in F]
        def ext(prefix, cj):
            Fj = frozenset(z for z in cocov[cj] if any(z in down[ci] for ci in prefix))
            for ci in prefix:
                for y in down[ci] & down[cj]:
                    if not any(z == y or y in down[z] for z in Fj): return None
            return Fj if rco(cj, Fj) is not None else None
        def bt(prefix, remF, remR):
            if not remF and not remR: return tuple(prefix)
            pool = remF if remF else remR
            for cj in pool:
                if ext(prefix, cj) is not None:
                    if remF: res = bt(prefix+[cj], [t for t in remF if t != cj], remR)
                    else: res = bt(prefix+[cj], remF, [t for t in remR if t != cj])
                    if res is not None: return res
                else: stats['fail'] += 1
                if not backtrack: return None
            return None
        return bt([], Fl, Rl)
    r = rco(smodel.U(a), frozenset())
    return r, stats['fail'], rco.cache_info().currsize

if __name__ == '__main__':
    a = int(sys.argv[1])
    r, f, n = search(a)
    print('a', a, 'RCO' if r is not None else 'NO', 'states', n, 'fails', f)
    if r: print([smodel.name(t) for t in r])
