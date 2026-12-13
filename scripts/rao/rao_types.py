"""Collect the RAO chosen by the backtracking search on the success path, and test whether the chosen order
of atoms depends only on a local 'type' of (x, F)."""
import sys, smodel
from rao import make
sys.setrecursionlimit(100000)
CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 4

def compress(vals, cap=CAP):
    """map a list of nonneg ints to a canonical form preserving values <= 3 and order, gaps truncated at cap"""
    ds = sorted(set(vals))
    m = {}
    prev_real, prev_c = None, None
    for v in ds:
        if v <= 3: c = v
        else:
            g = v - prev_real
            c = prev_c + min(g, cap)
        m[v] = c; prev_real, prev_c = v, c
    return m

def ltype(x, a):
    B, f = x
    rs = [r for r, c in B]
    slack = a - sum(rs) - 2*f
    m = compress(rs + [3])  # include 3 as anchor
    return (tuple((m[r], c) for r, c in B), f, min(slack, CAP))

def atype(x, y, a):
    return ltype(y, a)

a = int(sys.argv[1])
rao, stats, E, rk, cov = make(a)
bot = smodel.D(0,0,0)
rao(bot, frozenset())
def lt(x, y): return x != y and smodel.leq(x, y)
table = {}
conflicts = 0
seen = set()
stack = [(bot, frozenset())]
while stack:
    x, F = stack.pop()
    if (x, F) in seen: continue
    seen.add((x, F))
    o = rao(x, F)
    if not o: continue
    m = compress([r for r, c in x[0]] + [r for y in cov[x] for r, c in y[0]] + [3])
    def tz(y):
        return (tuple(sorted((m.get(r, ('?', r)), c) for r, c in y[0])), y[1], y in F)
    key = (ltype(x, a), tuple(sorted(tz(y) for y in cov[x])))
    val = tuple(tz(y) for y in o)
    if key in table and table[key] != val:
        conflicts += 1
        if conflicts <= 5: print('conflict at', smodel.name(x), [smodel.name(t) for t in F], table[key], val)
    table.setdefault(key, val)
    for j, aj in enumerate(o):
        Fj = frozenset(z for z in cov[aj] if any(lt(o[i], z) for i in range(j)))
        stack.append((aj, Fj))
print('a', a, 'states', len(seen), 'distinct types', len(table), 'conflicts', conflicts)
