"""RAO search on S_{a,3} with instrumentation: count failed extension attempts (backtracks)."""
import sys, smodel
from functools import lru_cache
from rao import build
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
E, rk, up, cov = build(a)
top = smodel.U(a)
fails = []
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
            else:
                fails.append((x, F, tuple(prefix), aj))
        return None
    return bt([], Fl, Rl)
r = rao(smodel.D(0,0,0), frozenset())
print('a', a, 'RAO' if r is not None else 'NO', 'states', rao.cache_info().currsize, 'failed attempts', len(fails))
for f in fails[:10]:
    x, F, pre, aj = f
    print(' at', smodel.name(x), 'F=', [smodel.name(t) for t in F], 'prefix', [smodel.name(t) for t in pre], 'rejected', smodel.name(aj))
