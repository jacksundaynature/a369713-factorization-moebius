# Independent implementation for testing "Conjecture S" on intervals [x,y] of V_s.
# Blocks: tuples of nonnegative ints (vectors in N^c), nonzero.
import itertools, sys
from collections import Counter, defaultdict

def vadd(a, b):
    return tuple(i + j for i, j in zip(a, b))

def vsum(vs, dim):
    s = (0,) * dim
    for v in vs:
        s = vadd(s, v)
    return s

def vle(a, b):
    return all(i <= j for i, j in zip(a, b))

# ---------- multiset partitions ----------
def set_partitions(n):
    # all set partitions of range(n) as list of lists (restricted growth strings)
    if n == 0:
        yield []
        return
    def rec(i, blocks):
        if i == n:
            yield [list(b) for b in blocks]
            return
        for b in blocks:
            b.append(i)
            yield from rec(i + 1, blocks)
            b.pop()
        blocks.append([i])
        yield from rec(i + 1, blocks)
        blocks.pop()
    yield from rec(0, [])

_mpcache = {}
def mset_partitions(G):
    """distinct multiset partitions of tuple G (sorted); each partition is a sorted tuple of sorted tuples"""
    G = tuple(sorted(G))
    if G in _mpcache:
        return _mpcache[G]
    res = set()
    for sp in set_partitions(len(G)):
        res.add(tuple(sorted(tuple(sorted(G[i] for i in b)) for b in sp)))
    res = sorted(res)
    _mpcache[G] = res
    return res

def sub_msets(G, minsize=2):
    G = tuple(sorted(G))
    c = Counter(G)
    keys = sorted(c)
    out = []
    for counts in itertools.product(*[range(c[k] + 1) for k in keys]):
        if sum(counts) >= minsize:
            t = []
            for k, m in zip(keys, counts):
                t += [k] * m
            out.append(tuple(t))
    return out

def msub(a, b):
    """multiset difference a-b (b<=a assumed) on sorted tuples"""
    c = Counter(a)
    c.subtract(Counter(b))
    assert all(v >= 0 for v in c.values())
    return tuple(sorted(c.elements()))

def mle(a, b):
    ca, cb = Counter(a), Counter(b)
    return all(cb[k] >= v for k, v in ca.items())

# ---------- the interval ----------
def realizations(W, y):
    """realizations of y from W: set of tuples of groups (group = sorted tuple), aligned with sorted y.
    returned as canonical sorted tuple of (yval, group)"""
    W = tuple(sorted(W)); y = tuple(sorted(y))
    dim = len(W[0])
    k = len(y)
    res = set()
    cur = [[] for _ in range(k)]
    sums = [(0,) * dim for _ in range(k)]
    def rec(i):
        if i == len(W):
            if all(sums[j] == y[j] for j in range(k)):
                res.add(tuple(sorted((y[j], tuple(sorted(cur[j]))) for j in range(k))))
            return
        w = W[i]
        seen = set()
        for j in range(k):
            ns = vadd(sums[j], w)
            if not vle(ns, y[j]):
                continue
            key = (y[j], tuple(cur[j]))
            if key in seen:
                continue
            seen.add(key)
            cur[j].append(w); old = sums[j]; sums[j] = ns
            rec(i + 1)
            cur[j].pop(); sums[j] = old
    rec(0)
    return res

class Interval:
    def __init__(self, W, y):
        self.W = tuple(sorted(W)); self.y = tuple(sorted(y))
        self.dim = len(self.W[0])
        self.reals = realizations(self.W, self.y)
        # families: tuple of groups (size>=2), sorted
        fam = {}
        self.real_fams = set()
        for R in self.reals:
            groups = [g for (_, g) in R]
            big = tuple(sorted(g for g in groups if len(g) >= 2))
            self.real_fams.add(big)
            choices = [mset_partitions(g) for g in groups]
            for combo in itertools.product(*choices):
                parts = tuple(sorted(p for P in combo for p in P if len(p) >= 2))
                if parts not in fam:
                    fam[parts] = self.value(parts)
        self.fam = fam  # family -> value z
        self.Z = sorted(set(fam.values()))
        self.idx = {z: i for i, z in enumerate(self.Z)}
        self.coincidence_free = (len(fam) == len(self.Z))
        # covers
        n = len(self.Z)
        self.up = [set() for _ in range(n)]
        self.down = [set() for _ in range(n)]
        for i, z in enumerate(self.Z):
            L = len(z)
            seen = set()
            for a in range(L):
                for b in range(a + 1, L):
                    if (z[a], z[b]) in seen:
                        continue
                    seen.add((z[a], z[b]))
                    rest = z[:a] + z[a + 1:b] + z[b + 1:]
                    zz = tuple(sorted(rest + (vadd(z[a], z[b]),)))
                    j = self.idx.get(zz)
                    if j is not None:
                        self.up[i].add(j); self.down[j].add(i)
        self.rank = [len(self.W) - len(z) for z in self.Z]

    def value(self, parts):
        used = []
        for p in parts:
            used += list(p)
        rest = msub(self.W, tuple(sorted(used)))
        return tuple(sorted(rest + tuple(vsum(p, self.dim) for p in parts)))

# ---------- poset isomorphism (Hasse digraphs) ----------
def refine_colors(P):
    n = len(P.Z)
    col = [(P.rank[i], len(P.up[i]), len(P.down[i])) for i in range(n)]
    # relabel
    def relabel(c):
        m = {v: k for k, v in enumerate(sorted(set(c)))}
        return [m[v] for v in c], sorted(Counter(c).items())
    col, _ = relabel(col)
    for _ in range(n + 1):
        new = [(col[i], tuple(sorted(col[j] for j in P.up[i])), tuple(sorted(col[j] for j in P.down[i]))) for i in range(n)]
        newl, _ = relabel(new)
        if len(set(newl)) == len(set(col)):
            break
        col = newl
    return col

def wl_hash(P, rounds=None):
    # isomorphism invariant: multiset of iterated colours (labels are canonical strings)
    n = len(P.Z)
    col = [str((P.rank[i], len(P.up[i]), len(P.down[i]))) for i in range(n)]
    nclass = len(set(col))
    for _ in range(n + 1):
        new = [str((col[i], sorted(col[j] for j in P.up[i]), sorted(col[j] for j in P.down[i]))) for i in range(n)]
        # compress canonically via hashing strings (canonical since content-based)
        import hashlib
        new = [hashlib.sha1(s.encode()).hexdigest()[:16] for s in new]
        if len(set(new)) == nclass:
            col = new
            break
        nclass = len(set(new)); col = new
    return (n, tuple(sorted(Counter(col).items())))

def find_iso(P, Q, want_all=False):
    """backtracking isomorphism of Hasse diagrams; returns a mapping list or None"""
    n = len(P.Z)
    if n != len(Q.Z):
        return None
    # joint colour refinement on disjoint union for candidate restriction
    import hashlib
    def init(X, i):
        return str((X.rank[i], len(X.up[i]), len(X.down[i])))
    cp = [init(P, i) for i in range(n)]; cq = [init(Q, i) for i in range(n)]
    for _ in range(2 * n + 2):
        np_ = [hashlib.sha1(str((cp[i], sorted(cp[j] for j in P.up[i]), sorted(cp[j] for j in P.down[i]))).encode()).hexdigest() for i in range(n)]
        nq_ = [hashlib.sha1(str((cq[i], sorted(cq[j] for j in Q.up[i]), sorted(cq[j] for j in Q.down[i]))).encode()).hexdigest() for i in range(n)]
        if Counter(np_) != Counter(nq_):
            return None
        stable = len(set(np_)) == len(set(cp))
        cp, cq = np_, nq_
        if stable:
            break
    byc = defaultdict(list)
    for j in range(n):
        byc[cq[j]].append(j)
    order = sorted(range(n), key=lambda i: (P.rank[i], len(byc[cp[i]])))
    # better order: BFS by rank (so neighbours assigned)
    order = sorted(range(n), key=lambda i: P.rank[i])
    m = [-1] * n; used = [False] * n
    results = []
    def ok(i, j):
        for k in P.down[i]:
            if m[k] >= 0 and m[k] not in Q.down[j]:
                return False
        for k in P.up[i]:
            if m[k] >= 0 and m[k] not in Q.up[j]:
                return False
        # count consistency: number of assigned neighbours must match
        cnt_d = sum(1 for k in P.down[i] if m[k] >= 0)
        cnt_dq = sum(1 for k in Q.down[j] if used[k])
        if cnt_d != cnt_dq:
            return False
        cnt_u = sum(1 for k in P.up[i] if m[k] >= 0)
        cnt_uq = sum(1 for k in Q.up[j] if used[k])
        return cnt_u == cnt_uq
    sys.setrecursionlimit(10000)
    def rec(t):
        if t == n:
            results.append(list(m))
            return not want_all
        i = order[t]
        for j in byc[cp[i]]:
            if not used[j] and ok(i, j):
                m[i] = j; used[j] = True
                if rec(t + 1):
                    return True
                m[i] = -1; used[j] = False
        return False
    rec(0)
    if want_all:
        return results
    return results[0] if results else None

def check_iso_map(P, Q, m):
    """independent certificate check via full order relation (not covers)"""
    def leq_mat(X):
        n = len(X.Z)
        # transitive closure upward
        reach = [None] * n
        order = sorted(range(n), key=lambda i: -X.rank[i])
        for i in order:
            s = {i}
            for j in X.up[i]:
                s |= reach[j]
            reach[i] = s
        return reach
    rp, rq = leq_mat(P), leq_mat(Q)
    n = len(P.Z)
    if sorted(m) != list(range(n)):
        return False
    for i in range(n):
        if {m[j] for j in rp[i]} != rq[m[i]]:
            return False
    return True

# ---------- product of posets ----------
class ProdPoset:
    def __init__(self, A, B):
        na, nb = len(A.Z), len(B.Z)
        self.Z = [(a, b) for a in range(na) for b in range(nb)]
        idx = {z: i for i, z in enumerate(self.Z)}
        self.up = [set() for _ in self.Z]; self.down = [set() for _ in self.Z]
        self.rank = [A.rank[a] + B.rank[b] for (a, b) in self.Z]
        for i, (a, b) in enumerate(self.Z):
            for a2 in A.up[a]:
                j = idx[(a2, b)]; self.up[i].add(j); self.down[j].add(i)
            for b2 in B.up[b]:
                j = idx[(a, b2)]; self.up[i].add(j); self.down[j].add(i)
