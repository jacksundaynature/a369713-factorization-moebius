"""Faster exact computation of first-kind Whitney numbers w_k(lambda).

mu(0,x) depends only on the lower interval [0,x], i.e. on the multiset of blocks of x.
Reductions used (each elementary):
  * unit blocks of x can be deleted (they are fixed in every y <= x);
  * zero colours can be deleted and colours permuted;
  * if the blocks of x split into groups with disjoint colour supports, [0,x] is the
    product of the corresponding intervals, so mu is the product.
For a connected key, mu(0,x) = -sum_{y<x} mu(0,y), with y <= x enumerated as all ways to
refine each block of x independently (deduplicated as multisets).
w_k(lambda) = sum over x in V_lambda of rank k of mu(0,x).
"""
import sys, time, json
from itertools import product
from brute import mset_partitions, partitions_int

sys.setrecursionlimit(10000)

_ref = {}


def refinements(b):
    r = _ref.get(b)
    if r is None:
        r = mset_partitions(b)
        _ref[b] = r
    return r


def normalize(blocks):
    """blocks: iterable of equal-length tuples. returns list of connected keys."""
    bl = [b for b in blocks if sum(b) > 1]
    if not bl:
        return []
    d = len(bl[0])
    cols = [c for c in range(d) if any(b[c] for b in bl)]
    # components over colours
    parent = {c: c for c in cols}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for b in bl:
        sup = [c for c in cols if b[c]]
        for c in sup[1:]:
            ra, rb = find(sup[0]), find(c)
            if ra != rb:
                parent[ra] = rb
    comps = {}
    for b in bl:
        c0 = next(c for c in cols if b[c])
        comps.setdefault(find(c0), []).append(b)
    keys = []
    for grp in comps.values():
        cs = [c for c in cols if any(b[c] for b in grp)]
        cs.sort(key=lambda c: (sorted((b[c] for b in grp), reverse=True), sum(b[c] for b in grp)), reverse=True)
        key = tuple(sorted((tuple(b[c] for c in cs) for b in grp), reverse=True))
        keys.append(key)
    return keys


_mu = {}


def mu_key(key):
    v = _mu.get(key)
    if v is not None:
        return v
    if len(key) == 1 and sum(key[0]) == 2:
        _mu[key] = -1
        return -1
    seen = set()
    s = 0
    for combo in product(*[refinements(b) for b in key]):
        y = tuple(sorted((bb for part in combo for bb in part), reverse=True))
        if y in seen:
            continue
        seen.add(y)
        if len(y) == len(key):
            continue  # y == x
        s += mu_x(y)
    _mu[key] = -s
    return -s


def mu_x(blocks):
    r = 1
    for k in normalize(blocks):
        r *= mu_key(k)
        if r == 0:
            return 0
    return r


def whitney(lam):
    lam = tuple(lam)
    n = sum(lam)
    w = [0] * n
    E = mset_partitions(lam)
    for x in E:
        w[n - len(x)] += mu_x(x)
    return w, len(E)


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    simplefree = len(sys.argv) > 3 and sys.argv[3] == "sf"
    for n in range(lo, hi + 1):
        for lam in partitions_int(n):
            if simplefree and 1 in lam:
                continue
            t0 = time.time()
            w, N = whitney(lam)
            print(json.dumps({"shape": lam, "w": w, "N": N, "sec": round(time.time() - t0, 2), "memo": len(_mu)}), flush=True)
