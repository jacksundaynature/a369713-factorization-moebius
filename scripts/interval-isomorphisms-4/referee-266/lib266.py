"""REQ-266 referee library (independent; Python standard library only).
Does not import any code of REQ-257/259/261/263/264/265.

Model (ANS-259 Lemma 1): [0,x] ~ down-set of xbar in the universal poset of finite multisets of
non-unit monomials.  An element = sorted tuple of monomials (exponent tuples of fixed length d,
degree >= 2).  Lower covers of w: replace one monomial E by
  - two non-unit parts {P, E-P}
  - E - e_c (deg E >= 3)
  - nothing (deg E == 2).
"""
from itertools import product, permutations, combinations_with_replacement
from collections import defaultdict, deque


def deg(m): return sum(m)
def le(a, b): return all(p <= q for p, q in zip(a, b))
def add(a, b): return tuple(p + q for p, q in zip(a, b))
def sub(a, b): return tuple(p - q for p, q in zip(a, b))


def lower_covers(w):
    out = set()
    seen = set()
    for j, E in enumerate(w):
        if E in seen: continue
        seen.add(E)
        rest = w[:j] + w[j + 1:]
        dE = deg(E)
        if dE == 2:
            out.add(rest)
            continue
        for c in range(len(E)):
            if E[c]:
                F = list(E); F[c] -= 1
                out.add(tuple(sorted(rest + (tuple(F),))))
        for P in product(*[range(e + 1) for e in E]):
            if deg(P) < 2: continue
            Q = sub(E, P)
            if deg(Q) < 2 or P > Q: continue
            out.add(tuple(sorted(rest + (P, Q))))
    return out


class Poset:
    def __init__(self, top):
        top = tuple(sorted(tuple(m) for m in top if deg(m) >= 2))
        self.top = top
        idx = {top: 0}; el = [top]; down = [[]]
        q = deque([0])
        while q:
            i = q.popleft()
            for l in lower_covers(el[i]):
                k = idx.get(l)
                if k is None:
                    k = len(el); idx[l] = k; el.append(l); down.append([]); q.append(k)
                down[i].append(k)
        self.el = el; self.idx = idx; self.down = down
        self.up = [[] for _ in el]
        for i, ds in enumerate(down):
            for k in ds: self.up[k].append(i)
        self.n = len(el)

    def rank(self, i): return sum(deg(m) - 1 for m in self.el[i])
    def simple(self, i): return len(self.el[i]) == 1


# ------------------------------------------------------------------ isomorphisms (all)
def _refine(n, down, up, col):
    while True:
        sig = [(col[v], tuple(sorted(col[u] for u in down[v])), tuple(sorted(col[u] for u in up[v]))) for v in range(n)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        if len(keys) == len(set(col)): return new
        col = new


def wl(P):
    col = [0] * P.n
    col = _refine(P.n, P.down, P.up, col)
    # invariant: histogram of final signatures computed in the joint scheme is not canonical
    # by itself; use round-by-round histograms
    c = [0] * P.n; hist = []
    for _ in range(60):
        sig = [(c[v], tuple(sorted(c[u] for u in P.down[v])), tuple(sorted(c[u] for u in P.up[v]))) for v in range(P.n)]
        keys = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        h = defaultdict(int)
        for s in sig: h[s] += 1
        hist.append(tuple(sorted(h.items())))
        if len(keys) == len(set(c)): break
        c = new
    return (P.n, hash(tuple(hist)))


def isos(A, B, want_all=True, limit=200000, init=None, accept=None):
    """all order isomorphisms A -> B as lists f (f[i] = index in B)."""
    if A.n != B.n: return []
    nA = A.n; n = 2 * nA
    down = [list(x) for x in A.down] + [[k + nA for k in x] for x in B.down]
    up = [list(x) for x in A.up] + [[k + nA for k in x] for x in B.up]
    out = []
    def rec(col):
        col = _refine(n, down, up, col)
        cA = defaultdict(list); cB = defaultdict(list)
        for v in range(nA): cA[col[v]].append(v)
        for v in range(nA, n): cB[col[v]].append(v)
        if set(cA) != set(cB) or any(len(cA[c]) != len(cB[c]) for c in cA): return False
        cell = None
        for c in cA:
            if len(cA[c]) > 1 and (cell is None or len(cA[c]) < len(cA[cell])): cell = c
        if cell is None:
            f = [0] * nA
            for c in cA: f[cA[c][0]] = cB[c][0] - nA
            for v in range(nA):
                if sorted(f[u] for u in A.down[v]) != sorted(B.down[f[v]]): return False
            if accept is not None and not accept(f): return False
            out.append(f)
            if len(out) > limit: raise RuntimeError('too many isos')
            return not want_all
        v = cA[cell][0]; fresh = max(col) + 1
        for w in cB[cell]:
            c2 = list(col); c2[v] = fresh; c2[w] = fresh
            if rec(c2) and not want_all: return True
        return bool(out) and not want_all
    rec(list(init) if init else [0] * n)
    return out


# ------------------------------------------------------------------ colours / canonical forms
def ncolors(x): return len(x[0]) if x else 0


def canon(x):
    """canonical form of a multiset of monomials under colour permutation (drop unused colours)."""
    x = [tuple(m) for m in x if deg(m) >= 2]
    if not x: return ()
    d = len(x[0])
    used = [c for c in range(d) if any(m[c] for m in x)]
    def sig(c):
        return tuple(sorted((m[c], tuple(sorted(m))) for m in x if m[c]))
    groups = defaultdict(list)
    for c in used: groups[sig(c)].append(c)
    keys = sorted(groups)
    best = None
    def perms(i):
        if i == len(keys):
            yield []
            return
        for p in permutations(groups[keys[i]]):
            for rest in perms(i + 1):
                yield list(p) + rest
    for order in perms(0):
        y = tuple(sorted(tuple(m[c] for c in order) for m in x))
        if best is None or y < best: best = y
    return best


def atoms(x):
    s = set()
    for m in x:
        for D in product(*[range(e + 1) for e in m]):
            if deg(D) == 2: s.add(D)
    return s


def Mset(x):
    s = set()
    for m in x:
        for D in product(*[range(e + 1) for e in m]):
            if deg(D) >= 2: s.add(D)
    return s


def pad(x, d): return tuple(sorted(tuple(m) + (0,) * (d - len(m)) for m in x))


# ------------------------------------------------------------------ partners
def candidates(r, a, maxcol):
    """all multisets of non-unit monomials over maxcol colours with rank r and exactly a atoms,
    up to colour permutation (canonical forms)."""
    mons = []
    for dg in range(2, r + 2):
        for m in _mon_of_deg(dg, maxcol):
            if len(atoms([m])) <= a: mons.append(m)
    mons.sort()
    res = set()
    def rec(start, rem, cur, at):
        if rem == 0:
            if len(at) == a: res.add(canon(cur))
            return
        for i in range(start, len(mons)):
            m = mons[i]
            if deg(m) - 1 > rem: continue
            na = at | atoms([m])
            if len(na) > a: continue
            rec(i, rem - deg(m) + 1, cur + [m], na)
    rec(0, r, [], set())
    return res


def _mon_of_deg(dg, d):
    for comb in combinations_with_replacement(range(d), dg):
        m = [0] * d
        for c in comb: m[c] += 1
        yield tuple(m)


def partners(t, maxcol=None):
    """all x' (canonical, padded to maxcol colours) with down(x') iso down(t)."""
    P = Poset(t)
    r = P.rank(0); a = len(atoms(t))
    if maxcol is None: maxcol = 2 * a
    h = wl(P)
    out = []
    for c in candidates(r, a, maxcol):
        Q = Poset(pad(c, maxcol))
        if Q.n != P.n or wl(Q) != h: continue
        if isos(P, Q, want_all=False): out.append(pad(c, maxcol))
    return out


# ------------------------------------------------------------------ normal form N and gluing psi
def r2_splittable(x, j):
    T = x[j]
    for u in range(len(T)):
        k = T[u]
        if k not in (3, 4): continue
        others = [c for c in range(len(T)) if c != u and T[c]]
        if len(others) > 1 or (others and T[others[0]] != 1): continue
        if all(x[i][u] <= 1 for i in range(len(x)) if i != j):
            return u
    return None


def shares(A, B):
    """A and B share a non-unit monomial divisor"""
    g = tuple(min(p, q) for p, q in zip(A, B))
    return deg(g) >= 2


def normal_form(x, once=False):
    x = [tuple(m) for m in x if deg(m) >= 2]
    while True:
        changed = False
        new = []
        for j in range(len(x)):
            u = r2_splittable(x, j)
            if u is not None:
                e = [0] * len(x[j]); e[u] = 2
                new.append(tuple(e)); new.append(sub(x[j], tuple(e)) if False else _minus_u(x[j], u))
                changed = True
            else:
                new.append(x[j])
        x = new
        new = []
        for j, T in enumerate(x):
            if sorted(v for v in T if v) == [1, 2] and not any(shares(T, x[i]) for i in range(len(x)) if i != j):
                u = T.index(2)
                e = [0] * len(T); e[u] = 2
                f = list(T); f[u] = 1
                new.append(tuple(e)); new.append(tuple(f)); changed = True
            else:
                new.append(T)
        x = new
        if not changed or once: return tuple(sorted(x))


def _minus_u(T, u):
    f = list(T); f[u] -= 1
    return tuple(f)


def sums_below(T, M):
    """set of sorted tuples of elements of M (multisets, r>=1) with sum <= T"""
    Ms = sorted(m for m in M if le(m, T))
    out = set()
    def rec(i, rem, cur):
        if cur: out.add(tuple(cur))
        for j in range(i, len(Ms)):
            if le(Ms[j], rem):
                rec(j, sub(rem, Ms[j]), cur + [Ms[j]])
    rec(0, T, [])
    return out


def find_psi(x, y):
    """search bijection psi: M(x)->M(y) satisfying Theorem I (a),(b).  Returns psi or None."""
    Mx = sorted(Mset(x), key=lambda m: (deg(m), m)); My = Mset(y)
    if len(Mx) != len(My): return None
    from collections import Counter
    if Counter(deg(m) for m in Mx) != Counter(deg(m) for m in My): return None
    SBx = {T: sums_below(T, Mx) for T in Mx}
    SBy = {T: sums_below(T, My) for T in My}
    xb = Counter(x); yb = Counter(y)
    Myl = sorted(My, key=lambda m: (deg(m), m))
    psi = {}; used = set()
    def consistent(D):
        # check divisibility both ways with assigned
        for E, F in psi.items():
            if le(E, D) != le(F, psi[D]) or le(D, E) != le(psi[D], F): return False
        return True
    def check_sums():
        for T in Mx:
            if len(SBx[T]) != len(SBy[psi[T]]): return False
            for S in SBx[T]:
                if tuple(sorted(psi[m] for m in S)) not in SBy[psi[T]]: return False
        return Counter(psi[m] for m in x) == yb
    def local_ok(T):
        # all divisors of T have degree <= deg T and are assigned (degree order): check sums at T
        if len(SBx[T]) != len(SBy[psi[T]]): return False
        return all(tuple(sorted(psi[m] for m in S)) in SBy[psi[T]] for S in SBx[T])
    def rec(i):
        if i == len(Mx): return check_sums()
        D = Mx[i]
        for F in Myl:
            if F in used or deg(F) != deg(D): continue
            if xb.get(D, 0) != yb.get(F, 0): continue
            psi[D] = F; used.add(F)
            if consistent(D) and local_ok(D):
                if rec(i + 1): return True
            del psi[D]; used.discard(F)
        return False
    return dict(psi) if rec(0) else None


# ------------------------------------------------------------------ faster candidate generation
def _mons_rg(dg, used, maxcol):
    """monomials of degree dg whose colours are a subset of {0..used-1} plus new colours forming
    exactly {used..used+j-1}, any exponents (restricted growth)."""
    for j in range(0, dg + 1):
        if used + j > maxcol: break
        cols = list(range(used + j))
        for comb in combinations_with_replacement(cols, dg):
            s = set(comb)
            if any(c not in s for c in range(used, used + j)): continue
            m = [0] * maxcol
            for c in comb: m[c] += 1
            yield tuple(m), used + j


def candidates2(r, a, maxcol):
    """same output as candidates(); blocks in non-increasing degree, colours by first appearance."""
    res = set()
    def rec(rem, maxdeg, used, cur, at):
        if rem == 0:
            if len(at) == a: res.add(canon(cur))
            return
        for dg in range(min(maxdeg, rem + 1), 1, -1):
            for m, nu in _mons_rg(dg, used, maxcol):
                na = at | atoms([m])
                if len(na) > a: continue
                rec(rem - dg + 1, dg, nu, cur + [m], na)
    rec(r, r + 1, 0, [], set())
    return res


def partners2(t, maxcol=None):
    P = Poset(t)
    r = P.rank(0); a = len(atoms(t))
    if maxcol is None: maxcol = 2 * a
    h = wl(P)
    out = []
    for c in candidates2(r, a, maxcol):
        Q = Poset(pad(c, maxcol))
        if Q.n != P.n or wl(Q) != h: continue
        if isos(P, Q, want_all=False): out.append(pad(c, maxcol))
    return out


def show(m):
    s = ''
    for c, e in enumerate(m):
        if e: s += 'uvcdefgh'[c] + (str(e) if e > 1 else '')
    return s


def showe(e): return '{' + ','.join(show(m) for m in e) + '}'


def induced(P, Q, f):
    psi = {}
    for i in range(P.n):
        if P.simple(i) != Q.simple(f[i]): return False
        if P.simple(i): psi[P.el[i][0]] = Q.el[f[i]][0]
    return all(tuple(sorted(psi[m] for m in P.el[i])) == Q.el[f[i]] for i in range(P.n))


def psi_exists(x, y):
    """exists a monomial-induced isomorphism down(x)->down(y) (= Theorem I psi)"""
    P = Poset(x); Q = Poset(y)
    if P.n != Q.n: return False
    init = [int(P.simple(i)) for i in range(P.n)] + [int(Q.simple(i)) for i in range(Q.n)]
    return bool(isos(P, Q, want_all=False, init=init, accept=lambda f: induced(P, Q, f)))
