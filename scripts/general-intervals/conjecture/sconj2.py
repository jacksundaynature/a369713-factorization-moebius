# Conjecture S machinery: hypotheses, M_val, psi search, factors, normal form N.
import itertools
from collections import Counter, defaultdict
from sconj import *

# ---------- hypotheses ----------
def inert_values(I, strict=True):
    """values v of y that are inert. strict=True: reject if, for some value v, NOT (exists realization
    where all v-groups have size>=2)  [covers both readings: 'all copies singleton' and 'some copy singleton']"""
    bad = []
    for v in set(I.y):
        okv = False
        for R in I.reals:
            gs = [g for (val, g) in R if val == v]
            if all(len(g) >= 2 for g in gs):
                okv = True; break
        if not okv:
            bad.append(v)
    return bad

def inert_values_all(I):
    """reading A: v inert iff in every realization all v-groups are singletons"""
    bad = []
    for v in set(I.y):
        if all(all(len(g) == 1 for (val, g) in R if val == v) for R in I.reals):
            bad.append(v)
    return bad

def Mval(I):
    S = set()
    for R in I.reals:
        for (_, g) in R:
            if len(g) >= 2:
                for t in sub_msets(g, 2):
                    S.add(t)
    return sorted(S)

def sum_condition(I, M=None):
    """True iff no W-block value is a positive N-combination of sigma(T), T in M_val"""
    if M is None:
        M = Mval(I)
    sig = sorted(set(vsum(t, I.dim) for t in M))
    for w in set(I.W):
        # reachable set of vectors <= w from sums of sig (>=1 term)
        reach = set()
        frontier = [s for s in sig if vle(s, w)]
        reach |= set(frontier)
        while frontier:
            nf = []
            for a in frontier:
                for s in sig:
                    b = vadd(a, s)
                    if vle(b, w) and b not in reach:
                        reach.add(b); nf.append(b)
            frontier = nf
        if w in reach:
            return False
    return True

def hypotheses(I):
    return (not inert_values(I)) and sum_condition(I)

# ---------- structure for psi ----------
class Struct:
    def __init__(self, I):
        self.I = I
        self.M = Mval(I)
        self.id = {t: i for i, t in enumerate(self.M)}
        n = len(self.M)
        self.size = [len(t) for t in self.M]
        # (a): for each T, families of M-elements with sum <= T
        relA = set()
        for T in self.M:
            fams = set()
            for P in mset_partitions(T):
                big = [p for p in P if len(p) >= 2]
                for r in range(1, len(big) + 1):
                    for sub in itertools.combinations(range(len(big)), r):
                        fams.add(tuple(sorted(self.id[big[s]] for s in sub)))
            for f in fams:
                relA.add((f, self.id[T]))
        self.relA = relA
        self.relB = set(tuple(sorted(self.id[g] for g in rf)) for rf in I.real_fams)
        # realizable families with classes
        self.F = {}
        for f, z in I.fam.items():
            self.F[tuple(sorted(self.id[g] for g in f))] = I.idx[z]
        cls = Counter(self.F.values())
        self.clsize = cls
        # signatures
        sig = []
        for i in range(n):
            a_T = sum(1 for (f, T) in relA if T == i)
            a_D = sum(f.count(i) for (f, T) in relA)
            b = sum(r.count(i) for r in self.relB)
            fc = tuple(sorted((f.count(i), cls[c]) for f, c in self.F.items() if i in f))
            sig.append((self.size[i], a_T, a_D, b, fc))
        self.sig = sig
        self.gsig = (n, len(relA), len(self.relB), len(self.F), tuple(sorted(cls.values())), tuple(sorted(Counter(sig).items())))

def find_psi(S1, S2, limit_nodes=2_000_000):
    """search bijection psi: M1->M2 preserving size, (a), (b), (c). returns mapping or None.
    Raises RuntimeError if node limit exceeded."""
    if S1.gsig != S2.gsig:
        return None
    n = len(S1.M)
    cand = defaultdict(list)
    for j in range(n):
        cand[S2.sig[j]].append(j)
    order = sorted(range(n), key=lambda i: (len(cand[S1.sig[i]]), -S1.size[i]))
    pos = {i: t for t, i in enumerate(order)}
    # attach relations to the last-assigned position
    chkA = defaultdict(list)
    for (f, T) in S1.relA:
        last = max(pos[x] for x in f + (T,))
        chkA[last].append((f, T))
    chkB = defaultdict(list)
    for r in S1.relB:
        if r:
            chkB[max(pos[x] for x in r)].append(r)
    chkF = defaultdict(list)
    for f, c in S1.F.items():
        if f:
            chkF[max(pos[x] for x in f)].append((f, c))
    A2 = S2.relA; B2 = S2.relB; F2 = S2.F
    m = [-1] * n; used = [False] * n
    nodes = [0]
    clsmap = {}; clsrev = {}
    # empty family
    if () in S1.F:
        if () not in F2:
            return None
        clsmap[S1.F[()]] = F2[()]; clsrev[F2[()]] = S1.F[()]
    def img(f):
        return tuple(sorted(m[x] for x in f))
    def rec(t):
        nodes[0] += 1
        if nodes[0] > limit_nodes:
            raise RuntimeError("node limit")
        if t == n:
            return True
        i = order[t]
        for j in cand[S1.sig[i]]:
            if used[j]:
                continue
            m[i] = j; used[j] = True
            good = True
            for (f, T) in chkA[t]:
                if (img(f), m[T]) not in A2:
                    good = False; break
            if good:
                for r in chkB[t]:
                    if img(r) not in B2:
                        good = False; break
            added = []
            if good:
                for (f, c) in chkF[t]:
                    g = img(f)
                    c2 = F2.get(g)
                    if c2 is None:
                        good = False; break
                    if c in clsmap:
                        if clsmap[c] != c2:
                            good = False; break
                    else:
                        if c2 in clsrev:
                            good = False; break
                        clsmap[c] = c2; clsrev[c2] = c; added.append(c)
            if good and rec(t + 1):
                return True
            for c in added:
                del clsrev[clsmap[c]]; del clsmap[c]
            m[i] = -1; used[j] = False
        return False
    if rec(0):
        # final full verification in both directions (counts equal so bijective on relations suffices)
        A_img = set((img(f), m[T]) for (f, T) in S1.relA)
        assert A_img == A2
        assert set(img(r) for r in S1.relB) == B2
        assert set(img(f) for f in S1.F) == set(F2)
        return list(m)
    return None

# ---------- factors ----------
def sub_mset_splits(y):
    """splits of multiset y into (y1,y2), both nonempty, y1 canonical (each unordered split once-ish)"""
    y = tuple(sorted(y))
    out = set()
    for t in sub_msets(y, 1):
        if 0 < len(t) < len(y):
            r = msub(y, t)
            key = tuple(sorted([t, r]))
            out.add(key)
    return sorted(out)

FACTOR_INTERSECT = True

def factorize(I, cache=None):
    """finest decomposition into y-split product factors. returns list of Interval."""
    for (y1, y2) in sub_mset_splits(I.y):
        if FACTOR_INTERSECT:
            common = None
            for R in I.reals:
                c1 = Counter(y1)
                byv = defaultdict(list)
                for (v, g) in R:
                    byv[v].append(g)
                opts = []
                for v, gs in byv.items():
                    k = c1.get(v, 0)
                    opts.append(set(tuple(sorted(sum((list(gs[i]) for i in comb), []))) for comb in itertools.combinations(range(len(gs)), k)))
                here = set(tuple(sorted(sum((list(c) for c in combo), []))) for combo in itertools.product(*opts))
                common = here if common is None else (common & here)
                if not common:
                    break
            for W1 in sorted(common or []):
                W2 = msub(I.W, W1)
                if not W1 or not W2:
                    continue
                I1 = Interval(W1, y1); I2 = Interval(W2, y2)
                if len(I1.Z) * len(I2.Z) != len(I.Z):
                    continue
                if find_iso(ProdPoset(I1, I2), I) is None:
                    continue
                return factorize(I1) + factorize(I2)
            continue
        W1s = set()
        for R in I.reals:
            c1 = Counter(y1)
            g1 = []
            # realization R is tuple of (yval, group); need the multiset of W used by y1 blocks.
            # with equal y-values, any assignment of copies; groups for value v: choose c1[v] of them.
            # Requirement 'all realizations use same W1': consider all choices.
            byv = defaultdict(list)
            for (v, g) in R:
                byv[v].append(g)
            opts = []
            for v, gs in byv.items():
                k = c1.get(v, 0)
                opts.append(set(tuple(sorted(sum((list(gs[i]) for i in comb), []))) for comb in itertools.combinations(range(len(gs)), k)))
            for combo in itertools.product(*opts):
                W1s.add(tuple(sorted(sum((list(c) for c in combo), []))))
            if len(W1s) > 1:
                break
        if len(W1s) != 1:
            continue
        W1 = list(W1s)[0]
        W2 = msub(I.W, W1)
        if not W1 or not W2:
            continue
        I1 = Interval(W1, y1); I2 = Interval(W2, y2)
        if len(I1.Z) * len(I2.Z) != len(I.Z):
            continue
        PP = ProdPoset(I1, I2)
        m = find_iso(PP, I)
        if m is None:
            continue
        return factorize(I1) + factorize(I2)
    return [I]

# ---------- normal form ----------
def mono_of_group(g, colours):
    return tuple(sorted(Counter(colours[v] for v in g).items()))

def normal_form(monos):
    """monos: list of monomials as dict colour->exp. returns list of dicts (Definition 1.0')."""
    monos = [dict(m) for m in monos]
    out = []
    for i, T in enumerate(monos):
        big = [c for c, e in T.items() if e >= 2]
        split = False
        if len(big) == 1:
            u = big[0]; k = T[u]
            others = [c for c in T if c != u]
            if k in (3, 4) and (len(others) == 0 or (len(others) == 1 and T[others[0]] == 1)):
                if all(C.get(u, 0) <= 1 for j, C in enumerate(monos) if j != i):
                    split = True
        if split:
            out.append({u: 2})
            R = dict(T); R[u] = k - 1
            out.append(R)
        else:
            out.append(dict(T))
    def deg_gcd(A, B):
        return sum(min(A[c], B.get(c, 0)) for c in A)
    res = []
    for i, T in enumerate(out):
        if sum(T.values()) == 3 and len(T) == 2 and sorted(T.values()) == [1, 2]:
            adj = any(deg_gcd(T, C) >= 2 for j, C in enumerate(out) if j != i)
            if not adj:
                u = [c for c in T if T[c] == 2][0]; v = [c for c in T if T[c] == 1][0]
                res.append({u: 2}); res.append({u: 1, v: 1})
                continue
        res.append(T)
    return res

def interval_from_monos(monos):
    cols = sorted(set(c for m in monos for c in m))
    d = len(cols); ci = {c: k for k, c in enumerate(cols)}
    def unit(c):
        v = [0] * d; v[ci[c]] = 1; return tuple(v)
    W = []
    y = []
    for m in monos:
        vec = [0] * d
        for c, e in m.items():
            vec[ci[c]] += e
            W += [unit(c)] * e
        y.append(tuple(vec))
    return Interval(W, y)

REFACTOR = True

def conj_data(I):
    """list of Struct for the factors (coincidence-free factors replaced by N-form)."""
    out = []
    for F in factorize(I):
        if F.coincidence_free:
            assert len(F.real_fams) == 1
            vals = sorted(set(F.W))
            colours = {v: k for k, v in enumerate(vals)}
            rf = list(F.real_fams)[0]
            monos = [dict(mono_of_group(g, colours)) for g in rf]
            N = normal_form(monos)
            F2 = interval_from_monos(N)
            if REFACTOR:
                for G in factorize(F2):
                    out.append(('N', Struct(G)))
            else:
                out.append(('N', Struct(F2)))
        else:
            out.append(('raw', Struct(F)))
    return out

def conj_equiv(D1, D2):
    """exists bijection of factor lists with psi between matched factors"""
    if len(D1) != len(D2):
        return False
    n = len(D1)
    ok = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if D1[i][1].gsig == D2[j][1].gsig:
                ok[i][j] = find_psi(D1[i][1], D2[j][1]) is not None
    # perfect matching (small): brute force permutations / backtrack
    usedj = [False] * n
    def rec(i):
        if i == n:
            return True
        for j in range(n):
            if not usedj[j] and ok[i][j]:
                usedj[j] = True
                if rec(i + 1):
                    return True
                usedj[j] = False
        return False
    return rec(0)
