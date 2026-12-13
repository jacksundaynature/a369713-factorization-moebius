"""Which lower intervals [0^, x] of S_{a,3} have a recursive COATOM ordering (dual CL-shellable)?"""
import sys, smodel
from functools import lru_cache
from rao import build
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
E, rk, up, cov = build(a)
down = {x: frozenset(y for y in E if x in up[y]) for x in E}
cocov = {x: [y for y in down[x] if rk[y] == rk[x]-1] for x in E}
bot = smodel.D(0,0,0)
@lru_cache(None)
def rco(x, F):
    if rk[x] <= 2: return ()
    co = sorted(cocov[x])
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
                res = bt(prefix+[cj], [t for t in remF if t != cj], remR) if remF else bt(prefix+[cj], remF, [t for t in remR if t != cj])
                if res is not None: return res
        return None
    return bt([], Fl, Rl)
fails = [smodel.name(x) for x in sorted(E, key=lambda x: (rk[x], x)) if rk[x] >= 3 and rco(x, frozenset()) is None]
print('a', a, 'lower intervals without recursive coatom ordering:', fails)
