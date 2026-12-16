"""Independent implementation (referee, REQ-264).  Python standard library only.
Does not import any code of REQ-257/259/261/262/263.

Objects:
  monomial  = tuple of nonnegative exponents over colours 0..d-1
  partition = sorted tuple of nonzero monomials (a multiset partition of their sum)
  [0,x]     = all multiset partitions refining x (built from the definition by binary splits)
"""
from itertools import product, permutations
from collections import defaultdict, deque


def deg(m): return sum(m)
def le(a, b): return all(p <= q for p, q in zip(a, b))
def add(a, b): return tuple(p + q for p, q in zip(a, b))
def sub(a, b): return tuple(p - q for p, q in zip(a, b))
def pad(bl, d): return [tuple(b) + (0,) * (d - len(b)) for b in bl]


def submonos(T, mindeg=1):
    return [m for m in product(*[range(e + 1) for e in T]) if deg(m) >= mindeg]


# ---------------------------------------------------------------- intervals from the definition
def down_set(x):
    """All multiset partitions refining x (x = list of monomials, same length).  Returns
    (elems, down, up): elems[i] a partition, down[i] = indices of lower covers (binary splits)."""
    start = tuple(sorted(tuple(b) for b in x))
    idx = {start: 0}; elems = [start]; down = [[]]; q = deque([0])
    while q:
        i = q.popleft(); p = elems[i]; seen = set()
        for j, E in enumerate(p):
            if deg(E) < 2 or E in seen: continue
            seen.add(E)
            rest = p[:j] + p[j + 1:]
            for P in submonos(E):
                Q = sub(E, P)
                if deg(Q) == 0 or P > Q: continue
                new = tuple(sorted(rest + (P, Q)))
                k = idx.get(new)
                if k is None:
                    k = len(elems); idx[new] = k; elems.append(new); down.append([]); q.append(k)
                if k not in down[i]: down[i].append(k)
    up = [[] for _ in elems]
    for i, ds in enumerate(down):
        for k in ds: up[k].append(i)
    return elems, down, up


def refines(z, w):
    """z <= w in the refinement order, decided directly: the blocks of z can be grouped
    (each block used once) so that the groups sum exactly to the blocks of w."""
    z = sorted(z, key=lambda m: (-deg(m), m)); w = list(w)
    if sum(map(deg, z)) != sum(map(deg, w)): return False
    if len(z) and add_all(z) != add_all(w): return False
    rem = [list(b) for b in w]
    def go(i):
        if i == len(z): return all(deg(r) == 0 for r in rem)
        tried = set()
        for j in range(len(rem)):
            key = tuple(rem[j])
            if key in tried: continue
            if all(a <= b for a, b in zip(z[i], rem[j])):
                tried.add(key)
                for c in range(len(z[i])): rem[j][c] -= z[i][c]
                ok = go(i + 1)
                for c in range(len(z[i])): rem[j][c] += z[i][c]
                if ok: return True
        return False
    return go(0)


def add_all(bl):
    s = tuple(0 for _ in bl[0])
    for b in bl: s = add(s, b)
    return s


# ---------------------------------------------------------------- exact isomorphism of Hasse digraphs
def _refine(n, down, up, col):
    while True:
        sig = [(col[v], tuple(sorted(col[u] for u in down[v])), tuple(sorted(col[u] for u in up[v]))) for v in range(n)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        if len(keys) == len(set(col)): return new
        col = new


def _union(A, B):
    (dA, uA), (dB, uB) = A, B
    nA = len(dA)
    down = [list(x) for x in dA] + [[k + nA for k in x] for x in dB]
    up = [list(x) for x in uA] + [[k + nA for k in x] for x in uB]
    return nA, down, up


def wl_hash(down, up):
    """isomorphism invariant: per-round histograms of WL signatures (labels are sorted, hence canonical)"""
    return (len(down), _hist(len(down), down, up))


def _hist(n, down, up):
    col = [0] * n; hist = []
    for _ in range(40):
        sig = [(col[v], tuple(sorted(col[u] for u in down[v])), tuple(sorted(col[u] for u in up[v]))) for v in range(n)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        cnt = defaultdict(int)
        for s in sig: cnt[s] += 1
        hist.append(tuple(sorted(cnt.items())))
        if len(keys) == len(set(col)): break
        col = new
    return hash(tuple(hist))


def find_isos(A, B, want_all=False, limit=10 ** 7):
    """A, B = (down, up).  Returns list of isomorphisms (dicts A-index -> B-index); at most one unless want_all."""
    nA = len(A[0])
    if nA != len(B[0]): return []
    _, down, up = _union(A, B)
    n = 2 * nA
    out = []; budget = [limit]
    def rec(col):
        budget[0] -= 1
        if budget[0] < 0: raise RuntimeError('budget')
        col = _refine(n, down, up, col)
        cA = defaultdict(list); cB = defaultdict(list)
        for v in range(nA): cA[col[v]].append(v)
        for v in range(nA, n): cB[col[v]].append(v)
        if set(cA) != set(cB) or any(len(cA[c]) != len(cB[c]) for c in cA): return False
        cell = None
        for c in cA:
            if len(cA[c]) > 1 and (cell is None or len(cA[c]) < len(cA[cell])): cell = c
        if cell is None:
            m = {cA[c][0]: cB[c][0] - nA for c in cA}
            for v in range(nA):
                if sorted(m[u] for u in down[v]) != sorted(k - nA for k in down[m[v] + nA]): return False
            out.append(m); return not want_all
        v = cA[cell][0]; fresh = max(col) + 1
        for w in cB[cell]:
            c2 = list(col); c2[v] = fresh; c2[w] = fresh
            if rec(c2): return True
        return False
    rec([0] * n)
    return out


def isomorphic(A, B): return bool(find_isos(A, B))


# ---------------------------------------------------------------- canonical form of x under colour renaming
def canon(bl):
    bl = [tuple(b) for b in bl if deg(b) >= 2]
    if not bl: return ()
    d = len(bl[0])
    used = [c for c in range(d) if any(b[c] for b in bl)]
    bl = [tuple(b[c] for c in used) for b in bl]; d = len(used)
    col = [0] * d
    for _ in range(d + 2):
        bsig = [tuple(sorted((b[c], col[c]) for c in range(d) if b[c])) for b in bl]
        sig = [(col[c], tuple(sorted((b[c], bsig[i]) for i, b in enumerate(bl) if b[c]))) for c in range(d)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        if len(set(new)) == len(set(col)) and _ >= 1: col = new; break
        col = new
    classes = defaultdict(list)
    for c in range(d): classes[col[c]].append(c)
    order = sorted(classes)
    size = 1
    for k in order:
        for i in range(2, len(classes[k]) + 1): size *= i
    if size > 200000: raise RuntimeError('canon too symmetric %r' % (bl,))
    best = None
    def perms(i):
        if i == len(order): yield []; return
        for p in permutations(classes[order[i]]):
            for r in perms(i + 1): yield list(p) + r
    for p in perms(0):
        cand = tuple(sorted(tuple(b[c] for c in p) for b in bl))
        if best is None or cand < best: best = cand
    return best


def connected(bl):
    n = len(bl); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j not in seen and sum(min(p, q) for p, q in zip(bl[i], bl[j])) >= 2: seen.add(j); st.append(j)
    return len(seen) == n


# ---------------------------------------------------------------- R2 normal form (with isolated (2,1) blocks)
def splittable(bl):
    out = []
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        for u in range(len(T)):
            if T[u] not in (3, 4): continue
            oth = [c for c in range(len(T)) if c != u and T[c]]
            if len(oth) > 1 or (oth and T[oth[0]] != 1): continue
            if any(C[u] >= 2 for C in R): continue
            out.append((t, u))
    return out


def split(bl, t, u):
    T = bl[t]; d = len(T)
    return bl[:t] + bl[t + 1:] + [tuple(2 * (c == u) for c in range(d)), tuple(T[c] - (c == u) for c in range(d))]


def iso21(bl):
    """indices of blocks u^2 v sharing no non-unit monomial with any other block"""
    out = []
    for t, T in enumerate(bl):
        if sorted(e for e in T if e) != [1, 2]: continue
        if all(sum(min(p, q) for p, q in zip(T, C)) < 2 for k, C in enumerate(bl) if k != t): out.append(t)
    return out


def N(bl, with21=True):
    bl = [tuple(b) for b in bl if deg(b) >= 2]
    while True:
        sp = splittable(bl)
        if not sp: break
        bl = split(bl, *sp[0])
    if with21:
        for t in sorted(iso21(bl), reverse=True):
            T = bl[t]; u = T.index(2); v = T.index(1); d = len(T)
            bl = bl[:t] + bl[t + 1:] + [tuple(2 * (c == u) for c in range(d)), tuple((c in (u, v)) * 1 for c in range(d))]
    return bl


# ---------------------------------------------------------------- monomial-induced isomorphisms (Theorem I)
def Mset(bl):
    s = set()
    for b in bl: s.update(submonos(b, 2))
    return sorted(s, key=lambda m: (-deg(m), m))


def sums_below(M, T):
    """all multisets (sorted index tuples, length >= 2) of elements of M with sum <= T"""
    cand = [i for i, m in enumerate(M) if le(m, T)]
    out = []
    def go(start, acc, rem):
        if len(acc) >= 2: out.append(tuple(acc))
        for k in range(start, len(cand)):
            i = cand[k]
            if le(M[i], rem): go(k, acc + [i], sub(rem, M[i]))
    go(0, [], T)
    return out


def find_psi(x, y, want_all=False, limit=2 * 10 ** 6):
    d = max(len(x[0]), len(y[0])); x = pad(x, d); y = pad(y, d)
    Mx, My = Mset(x), Mset(y)
    if len(Mx) != len(My): return []
    mx = defaultdict(int); my = defaultdict(int)
    for b in x: mx[b] += 1
    for b in y: my[b] += 1
    n = len(Mx)
    lex = [[le(Mx[i], Mx[j]) for j in range(n)] for i in range(n)]
    ley = [[le(My[i], My[j]) for j in range(n)] for i in range(n)]
    def inv(M, L, mult, i): return (deg(M[i]), mult[M[i]], sum(L[k][i] for k in range(n)), sum(L[i][k] for k in range(n)))
    ix = [inv(Mx, lex, mx, i) for i in range(n)]; iy = [inv(My, ley, my, i) for i in range(n)]
    if sorted(ix) != sorted(iy): return []
    Sx = [set(sums_below(Mx, Mx[i])) for i in range(n)]
    Sy = [set(sums_below(My, My[i])) for i in range(n)]
    out = []; img = [None] * n; used = [False] * n; budget = [limit]
    def full_check():
        for i in range(n):
            mapped = {tuple(sorted(img[k] for k in s)) for s in Sx[i]}
            if mapped != Sy[img[i]]: return False
        return True
    def rec(i):
        budget[0] -= 1
        if budget[0] < 0: raise RuntimeError('psi budget')
        if i == n:
            if full_check():
                out.append({Mx[k]: My[img[k]] for k in range(n)}); return not want_all
            return False
        for j in range(n):
            if used[j] or iy[j] != ix[i]: continue
            if any(lex[i][k] != ley[j][img[k]] or lex[k][i] != ley[img[k]][j] for k in range(i)): continue
            img[i] = j; used[j] = True
            if rec(i + 1): return True
            used[j] = False
        img[i] = None
        return False
    rec(0)
    return out
