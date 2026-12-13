"""Does a single global total order omega on S induce an RAO greedily (F first, then by omega), with no backtracking?"""
import sys, smodel, itertools
from rao import build
sys.setrecursionlimit(100000)
a = int(sys.argv[1])
E, rk, up, cov = build(a); top = smodel.U(a)
def test(key):
    memo = {}
    def rao(x, F):
        if (x, F) in memo: return memo[(x, F)]
        if rk[top] - rk[x] <= 2: return True
        atoms = sorted(cov[x], key=lambda y: (0 if y in F else 1, key(y)))
        for j, aj in enumerate(atoms):
            Fj = frozenset(z for z in cov[aj] if any(z in up[ai] for ai in atoms[:j]))
            for ai in atoms[:j]:
                for y in up[ai] & up[aj]:
                    if not any(z == y or y in up[z] for z in Fj):
                        memo[(x, F)] = False; return False
            if not rao(aj, Fj): memo[(x, F)] = False; return False
        memo[(x, F)] = True; return True
    return rao(smodel.D(0,0,0), frozenset())
def feats(y):
    B, f = y
    rs = sorted(r for r, c in B); nb = len(B)
    return dict(f=f, nb=nb, rs=tuple(rs), rsr=tuple(sorted(rs, reverse=True)), B=B, w=sum(rs)+2*f, mx=max(rs))
cands = {
 'lex(B,f)': lambda y: y,
 'f desc, lex': lambda y: (-y[1], y[0]),
 'nb desc, f desc, rs': lambda y: (-feats(y)['nb'], -y[1], feats(y)['rs']),
 'nb desc, f desc, rsr': lambda y: (-feats(y)['nb'], -y[1], feats(y)['rsr']),
 'nb desc, f desc, -rsr': lambda y: (-feats(y)['nb'], -y[1], tuple(-t for t in feats(y)['rsr'])),
 'f desc, nb desc, rsr': lambda y: (-y[1], -feats(y)['nb'], feats(y)['rsr']),
 'f desc, nb desc, -rsr': lambda y: (-y[1], -feats(y)['nb'], tuple(-t for t in feats(y)['rsr'])),
 'w, f desc, nb desc, B': lambda y: (feats(y)['w'], -y[1], -feats(y)['nb'], y[0]),
 'w desc, f desc, nb desc, B': lambda y: (-feats(y)['w'], -y[1], -feats(y)['nb'], y[0]),
 'f desc, w desc, nb desc, B': lambda y: (-y[1], -feats(y)['w'], -feats(y)['nb'], y[0]),
}
for name, k in cands.items():
    print(a, name, test(k))
