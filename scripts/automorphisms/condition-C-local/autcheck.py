# brute force: does some automorphism of F(lam) send a singleton coatom c_q to a non-singleton coatom?
import sys, time
from explore1 import partitions, kind
from poset import *
sys.setrecursionlimit(10000)
def build(lam):
    E = F(lam); idx = {x: i for i, x in enumerate(E)}
    up = [set() for _ in E]; dn = [set() for _ in E]
    for x in E:
        for y in upcovers(x):
            up[idx[x]].add(idx[y]); dn[idx[y]].add(idx[x])
    return E, idx, up, dn
def refine_colors(E, up, dn):
    col = [(len(x), len(up[i]), len(dn[i])) for i, x in enumerate(E)]
    for _ in range(6):
        new = [(col[i], tuple(sorted(col[j] for j in up[i])), tuple(sorted(col[j] for j in dn[i]))) for i in range(len(E))]
        m = {c: k for k, c in enumerate(sorted(set(new)))}
        col2 = [m[c] for c in new]
        if len(set(col2)) == len(set(col)): col = col2; break
        col = col2
    return col
def find_aut(E, up, dn, col, a, b):
    n = len(E)
    order = sorted(range(n), key=lambda i: (-len(E[i]) if False else len(E[i])))  # coarse to fine: top first
    order = sorted(range(n), key=lambda i: len(E[i]))
    order.remove(a); order = [a] + order
    f = {a: b}; used = {b}
    def ok(i, j):
        if col[i] != col[j]: return False
        for k in up[i]:
            if k in f and f[k] not in up[j]: return False
        for k in dn[i]:
            if k in f and f[k] not in dn[j]: return False
        return True
    if not ok(a, b): return None
    def rec(t):
        if t == n: return True
        i = order[t]
        for j in range(n):
            if j in used or col[j] != col[i]: continue
            if ok(i, j):
                f[i] = j; used.add(j)
                if rec(t + 1): return True
                del f[i]; used.discard(j)
        return False
    return dict(f) if rec(1) else None
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for Om in range(lo, hi + 1):
    for lam in partitions(Om):
        if len(lam) == 1 or max(lam) < 3: continue
        t0 = time.time()
        E, idx, up, dn = build(lam)
        col = refine_colors(E, up, dn)
        res = []
        for c in coatoms(lam):
            if kind(c, lam) != 'S3': continue
            for d in coatoms(lam):
                if kind(d, lam) == 'N' and col[idx[c]] == col[idx[d]]:
                    g = find_aut(E, up, dn, col, idx[c], idx[d])
                    res.append((c, d, g is not None))
        print(Om, lam, len(E), 'candidates', [(c, d) for c, d, ok in res], 'AUT-EXISTS' if any(ok for *_, ok in res) else 'none', round(time.time() - t0, 1), flush=True)
