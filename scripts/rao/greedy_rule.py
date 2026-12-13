"""Test simple explicit atom-ordering rules for an RAO of S_{a,3} WITHOUT backtracking.
Rule: atoms of [x,1^] in F come first, then the rest; within each group sorted by key(x, atom)."""
import sys, itertools, smodel
from rao import build
sys.setrecursionlimit(100000)

def cover_type(x, y):
    (Bx, fx), (By, fy) = x, y
    if len(By) < len(Bx): # merge
        # find merged blocks
        return ('M',)
    if fx == 0 and fy == 1: return ('F',)
    if fx == 1 and fy == 0:
        # absorbed into which block: the block of By not in Bx
        diff = list(By)
        for b in Bx:
            if b in diff: diff.remove(b)
        return ('A', diff[0])
    diff = list(By)
    for b in Bx:
        if b in diff: diff.remove(b)
    return ('R', diff[0])

def merged_info(x, y):
    (Bx, fx), (By, fy) = x, y
    diff = list(By)
    for b in Bx:
        if b in diff: diff.remove(b)
    return diff[0]

def make_key(typeorder, tiesign):
    def key(x, y):
        t = cover_type(x, y)
        info = t[1] if len(t) > 1 else (merged_info(x, y) if t[0] == 'M' else (0, 0))
        return (typeorder.index(t[0]), tiesign*info[0], tiesign*info[1])
    return key

def test(a, key, E=None, data=None):
    E, rk, up, cov = data
    top = smodel.U(a)
    memo = {}
    def rao(x, F):
        if (x, F) in memo: return memo[(x, F)]
        if rk[top] - rk[x] <= 2: memo[(x, F)] = True; return True
        atoms = sorted(cov[x], key=lambda y: (0 if y in F else 1, key(x, y)))
        ok = True
        for j, aj in enumerate(atoms):
            prefix = atoms[:j]
            Fj = frozenset(z for z in cov[aj] if any(z in up[ai] for ai in prefix))
            for ai in prefix:
                for y in up[ai] & up[aj]:
                    if not any(z == y or y in up[z] for z in Fj):
                        ok = False; break
                if not ok: break
            if not ok or not rao(aj, Fj): ok = False; break
        memo[(x, F)] = ok
        return ok
    return rao(smodel.D(0,0,0), frozenset())

if __name__ == '__main__':
    a = int(sys.argv[1])
    data = build(a)
    good = []
    for perm in itertools.permutations('FARM'):
        for s in (1, -1):
            if test(a, make_key(list(perm), s), data=data): good.append((''.join(perm), s))
    print('a', a, 'rules that work:', good)
