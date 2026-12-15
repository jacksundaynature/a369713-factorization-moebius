# Independent recomputation (referee REQ-237). Standard library only.
# V_lambda: elements = multisets of nonzero vectors in N^r summing to lambda.
# Order by definition: x <= y iff blocks of x can be grouped so that group sums are the blocks of y.
import sys, json, itertools
from fractions import Fraction
from functools import lru_cache

def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i+1:]

def vadd(a, b): return tuple(x+y for x, y in zip(a, b))

def norm(blocks): return tuple(sorted(blocks))

def coarsenings(x):
    """All y >= x, by definition: group the blocks of x (as a list) in all ways."""
    out = set()
    for p in set_partitions(range(len(x))):
        ys = []
        for grp in p:
            s = x[grp[0]]
            for i in grp[1:]:
                s = vadd(s, x[i])
            ys.append(s)
        out.add(norm(ys))
    return out

def build(lam):
    r = len(lam)
    units = []
    for c, m in enumerate(lam):
        e = tuple(1 if i == c else 0 for i in range(r))
        units += [e]*m
    bot = norm(units)
    up = {}
    stack = [bot]
    up_bot = coarsenings(bot)
    elems = sorted(up_bot, key=lambda t: -len(t))
    for x in elems:
        up[x] = coarsenings(x)
    top = (tuple(lam),)
    return bot, top, elems, up

def hasse(elems, up):
    cov = {}
    for x in elems:
        cand = sorted(up[x] - {x}, key=lambda t: -len(t))
        mins = []
        for y in cand:
            if not any(y in up[z] for z in mins):
                mins.append(y)
        cov[x] = mins
    return cov

def analyse(lam):
    bot, top, elems, up = build(lam)
    cov = hasse(elems, up)
    # check covers == two-block merges
    for x in elems:
        merges = set()
        for i in range(len(x)):
            for j in range(i+1, len(x)):
                merges.add(norm([x[k] for k in range(len(x)) if k not in (i, j)] + [vadd(x[i], x[j])]))
        assert merges == set(cov[x]), (lam, x)
    # C = number of maximal chains bot->top (Hasse paths)
    order_desc = sorted(elems, key=lambda t: len(t))  # top first
    C = {}
    for x in order_desc:
        C[x] = 1 if x == top else sum(C[y] for y in cov[x])
    # maximal chains: also check all maximal chains have same length (graded)
    # mu(bot, y)
    down = {x: [] for x in elems}
    for x in elems:
        for y in up[x]:
            down[y].append(x)
    asc = sorted(elems, key=lambda t: -len(t))
    mu = {}
    for y in asc:
        mu[y] = 1 if y == bot else -sum(mu[z] for z in down[y] if z != y)
    # zeta polynomial: Z(m) = zeta^m(bot, top)
    R = len(bot) - 1
    vals = []
    v = {x: (1 if x == bot else 0) for x in elems}  # zeta^0
    for m in range(1, R+3):
        nv = {}
        for y in asc:
            nv[y] = sum(v[z] for z in down[y])
        v = nv
        vals.append((m, v[top]))
    # Lagrange interpolation, degree <= R; check extra point then evaluate at -1
    pts = vals[:R+1]
    def lag(t):
        s = Fraction(0)
        for i, (xi, yi) in enumerate(pts):
            term = Fraction(yi)
            for j, (xj, _) in enumerate(pts):
                if j != i:
                    term *= Fraction(t - xj, xi - xj)
            s += term
        return s
    assert lag(vals[-1][0]) == vals[-1][1]
    return dict(lam=lam, n=sum(lam), elems=len(elems), C=C[bot], mu=mu[top], Z2=vals[1][1] if len(vals) > 1 else None,
                Zm1=lag(-1), lead=None)

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n-p, p):
            yield (p,) + rest

if __name__ == "__main__":
    N = int(sys.argv[1])
    for n in range(1, N+1):
        for lam in partitions(n):
            d = analyse(lam)
            d['Zm1'] = str(d['Zm1'])
            print(json.dumps(d), flush=True)
