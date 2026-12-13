import sys, itertools, smodel
from rao import build
from greedy_rule import make_key
sys.setrecursionlimit(100000)
a = int(sys.argv[1]); perm = sys.argv[2]; s = int(sys.argv[3])
E, rk, up, cov = build(a); top = smodel.U(a)
key = make_key(list(perm), s)
memo = {}
def rao(x, F):
    if (x, F) in memo: return memo[(x, F)]
    if rk[top] - rk[x] <= 2: memo[(x, F)] = True; return True
    atoms = sorted(cov[x], key=lambda y: (0 if y in F else 1, key(x, y)))
    for j, aj in enumerate(atoms):
        prefix = atoms[:j]
        Fj = frozenset(z for z in cov[aj] if any(z in up[ai] for ai in prefix))
        for ai in prefix:
            for y in up[ai] & up[aj]:
                if not any(z == y or y in up[z] for z in Fj):
                    print('fail (ii) at', smodel.name(x), 'F=', [smodel.name(t) for t in F], 'order', [smodel.name(t) for t in atoms], 'ai', smodel.name(ai), 'aj', smodel.name(aj), 'y', smodel.name(y))
                    memo[(x, F)] = False; return False
        if not rao(aj, Fj):
            memo[(x, F)] = False; return False
    memo[(x, F)] = True; return True
print(rao(smodel.D(0,0,0), frozenset()))
