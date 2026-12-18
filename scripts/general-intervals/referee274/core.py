"""REF273: independent checks of ANS-273 from the definitions of paper 6, Section 1.
Values are tuples of ints (vectors in N^c). Standard library only."""
from collections import Counter, defaultdict
from itertools import product, combinations, permutations


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def vsum(vals, c):
    s = (0,) * c
    for v in vals:
        s = add(s, v)
    return s


def key(ms):
    return tuple(sorted(ms))


def submultisets(ms):
    cnt = Counter(ms)
    items = sorted(cnt)
    for ks in product(*[range(cnt[i] + 1) for i in items]):
        out = []
        for i, k in zip(items, ks):
            out += [i] * k
        yield tuple(out)


def msub(a, b):
    c = Counter(a)
    c.subtract(Counter(b))
    assert min(c.values(), default=0) >= 0
    return key(c.elements())


def contains(big, small):
    cb = Counter(big)
    return all(cb[x] >= n for x, n in Counter(small).items())


def set_partitions(n):
    """all set partitions of range(n) as lists of lists"""
    if n == 0:
        yield []
        return
    for p in set_partitions(n - 1):
        for i in range(len(p)):
            yield p[:i] + [p[i] + [n - 1]] + p[i + 1:]
        yield p + [[n - 1]]


_SP = {}


def all_multipartitions(W):
    """all multiset partitions of W (sorted tuple of sorted tuples)"""
    n = len(W)
    if n not in _SP:
        _SP[n] = list(set_partitions(n))
    out = set()
    for p in _SP[n]:
        out.add(key(key(W[i] for i in b) for b in p))
    return out


def realizations(W, y, c):
    W = key(W)
    y = key(y)
    return sorted(R for R in all_multipartitions(W) if key(vsum(cl, c) for cl in R) == y)


def groups_M(reals):
    M = set()
    for R in reals:
        for cl in R:
            for s in submultisets(cl):
                if len(s) >= 2:
                    M.add(s)
    return M


class Interval:
    def __init__(self, W, y, c, reals=None):
        self.c = c
        self.W = key(W)
        self.y = key(y)
        self.reals = realizations(self.W, self.y, c) if reals is None else sorted(reals)
        assert self.reals
        self.M = groups_M(self.reals)
        self.Wset = set(self.W)
        self.sumfree = all(vsum(g, c) not in self.Wset for g in self.M)
        good = {vsum(cl, c) for R in self.reals for cl in R if len(cl) >= 2}
        self.reduced = all(t in good for t in self.y)
        self._build()

    # ---- the poset from the definition: merge two entries ----
    def _build(self):
        c = self.c
        reach = {self.W}
        fr = [self.W]
        ups = {}
        while fr:
            nf = []
            for Z in fr:
                s = set()
                for i, j in combinations(range(len(Z)), 2):
                    Z2 = key(Z[:i] + Z[i + 1:j] + Z[j + 1:] + (add(Z[i], Z[j]),))
                    s.add(Z2)
                ups[Z] = s
                for Z2 in s:
                    if Z2 not in reach:
                        reach.add(Z2)
                        nf.append(Z2)
            fr = nf
        assert self.y in reach
        down = defaultdict(set)
        for Z, s in ups.items():
            for Z2 in s:
                down[Z2].add(Z)
        # elements = those in reach from which y is reachable
        ok = {self.y}
        st = [self.y]
        while st:
            Z = st.pop()
            for Z0 in down[Z]:
                if Z0 not in ok:
                    ok.add(Z0)
                    st.append(Z0)
        n = len(self.W)
        self.elems = sorted(ok, key=lambda Z: (n - len(Z), Z))
        self.idx = {Z: i for i, Z in enumerate(self.elems)}
        self.rank = [n - len(Z) for Z in self.elems]
        self.up = [set() for _ in self.elems]
        self.dn = [set() for _ in self.elems]
        for Z in self.elems:
            for Z2 in ups[Z]:
                if Z2 in ok:
                    self.up[self.idx[Z]].add(self.idx[Z2])
                    self.dn[self.idx[Z2]].add(self.idx[Z])
        # simple elements (valid under sum-freeness): one entry not a W value
        self.simple = {}
        for i, Z in enumerate(self.elems if self.sumfree else []):
            merged = [v for v in Z if v not in self.Wset]
            if len(merged) == 1:
                unm = [v for v in Z if v in self.Wset]
                g = msub(self.W, key(unm))
                self.simple[i] = g
        self.simple_of = {g: i for i, g in self.simple.items()}

    def size(self):
        return len(self.elems)

    def rank_sizes(self):
        return tuple(sorted(Counter(self.rank).items()))

    # ---- families ----
    def families_in(self, E):
        """nonempty families (sorted tuples of groups from M) whose sum is contained in E"""
        if not hasattr(self, '_fc'):
            self._fc = {}
        if E in self._fc:
            return self._fc[E]
        gs = sorted(g for g in self.M if contains(E, g))
        out = set()

        def rec(start, used, fam):
            if fam:
                out.add(tuple(fam))
            for k in range(start, len(gs)):
                g = gs[k]
                u2 = used + g
                if contains(E, u2):
                    rec(k, key(u2), fam + [g])
        rec(0, (), [])
        self._fc[E] = out
        return out

    def D(self):
        if hasattr(self, '_D'):
            return self._D
        Dset = set()
        for R in self.reals:
            per = []
            for cl in R:
                if len(cl) >= 2:
                    per.append([()] + sorted(self.families_in(cl)))
            for combo in product(*per):
                fam = []
                for f in combo:
                    fam += list(f)
                Dset.add(key(fam))
        self._D = Dset
        return Dset

    def bracket(self, z):
        C = []
        for g in z:
            C += list(g)
        return key(list(msub(self.W, key(C))) + [vsum(g, self.c) for g in z])

    def value_injective(self):
        D = self.D()
        return len({self.bracket(z) for z in D}) == len(D)


# ---- isomorphisms of graded posets via covers ----
def isomorphisms(P, Q, limit=None):
    n = P.size()
    if n != Q.size() or P.rank_sizes() != Q.rank_sizes():
        return []
    inv_p = [(P.rank[i], len(P.up[i]), len(P.dn[i])) for i in range(n)]
    inv_q = [(Q.rank[i], len(Q.up[i]), len(Q.dn[i])) for i in range(n)]
    if sorted(inv_p) != sorted(inv_q):
        return []
    order = list(range(n))  # by rank already
    cand = [[j for j in range(n) if inv_q[j] == inv_p[i]] for i in range(n)]
    res = []
    m = [-1] * n
    used = [False] * n

    def rec(k):
        if limit is not None and len(res) >= limit:
            return
        if k == n:
            res.append(tuple(m))
            return
        i = order[k]
        for j in cand[i]:
            if used[j]:
                continue
            ok = True
            for d in P.dn[i]:
                if m[d] not in Q.dn[j]:
                    ok = False
                    break
            if ok:
                # down-degree equal and all lower covers mapped into lower covers => equal sets
                m[i] = j
                used[j] = True
                rec(k + 1)
                used[j] = False
                m[i] = -1
    rec(0)
    return res


# ---- local gluing test (Definition 1.2) for a bijection psi: M -> M' ----
def is_local(P, Q, psi):
    if set(psi) != P.M or set(psi.values()) != Q.M or len(set(psi.values())) != len(psi):
        return False
    # (a)
    for T in P.M:
        F = {key(psi[g] for g in f) for f in P.families_in(T)}
        if F != Q.families_in(psi[T]):
            return False
    # (b)
    def nontriv(R):
        return key(cl for cl in R if len(cl) >= 2)
    RP = {nontriv(R) for R in P.reals}
    RQ = {nontriv(R) for R in Q.reals}
    if {key(psi[g] for g in R) for R in RP} != RQ:
        return False
    # (c)
    DP, DQ = P.D(), Q.D()
    img = {z: key(psi[g] for g in z) for z in DP}
    if set(img.values()) != DQ:
        return False
    bp = {z: P.bracket(z) for z in DP}
    bq = {z: Q.bracket(z) for z in DQ}
    # A~B iff psi A ~ psi B : the partitions must correspond
    cls = defaultdict(set)
    for z in DP:
        cls[bp[z]].add(bq[img[z]])
    if any(len(v) != 1 for v in cls.values()):
        return False
    if len({next(iter(v)) for v in cls.values()}) != len(cls):
        return False
    return True


def psi_of_iso(P, Q, th):
    """the bijection M->M' induced by an isomorphism th, or None if th is not simple-preserving
    in both directions"""
    if {th[i] for i in P.simple} != set(Q.simple):
        return None
    return {g: Q.simple[th[i]] for i, g in P.simple.items()}


def local_gluings_direct(P, Q):
    """all size-preserving bijections psi: M -> M' satisfying (a),(b),(c) (direct search).
    (Size preservation is necessary: the induced isomorphism preserves rank.)"""
    bysize_p = defaultdict(list)
    bysize_q = defaultdict(list)
    for g in P.M:
        bysize_p[len(g)].append(g)
    for g in Q.M:
        bysize_q[len(g)].append(g)
    if {k: len(v) for k, v in bysize_p.items()} != {k: len(v) for k, v in bysize_q.items()}:
        return []
    sizes = sorted(bysize_p)
    srcs = [sorted(bysize_p[s]) for s in sizes]
    out = []
    for perms in product(*[list(permutations(sorted(bysize_q[s]))) for s in sizes]):
        psi = {}
        for src, pm in zip(srcs, perms):
            psi.update(dict(zip(src, pm)))
        if is_local(P, Q, psi):
            out.append(psi)
    return out


def splittings(P):
    """all (y1, W1) satisfying (P1) and (P2) of Proposition 2.6 (nonempty proper parts)"""
    out = []
    y = P.y
    c = P.c
    for y1 in set(submultisets(y)):
        if not y1 or len(y1) == len(y):
            continue
        cands = None
        for R in P.reals:
            poss = set()
            cls = list(R)
            for sub in set(submultisets(tuple(range(len(cls))))):
                pass
            # choose classes whose sums form y1
            for mask in range(1 << len(cls)):
                ch = [cls[i] for i in range(len(cls)) if mask >> i & 1]
                if key(vsum(cl, c) for cl in ch) == key(y1):
                    C = []
                    for cl in ch:
                        C += list(cl)
                    poss.add(key(C))
            cands = poss if cands is None else cands & poss
        for W1 in cands or ():
            W2 = msub(P.W, W1)
            y2 = msub(y, y1)
            n1 = Interval(W1, y1, c).size()
            n2 = Interval(W2, y2, c).size()
            if n1 * n2 == P.size():
                out.append((y1, W1))
    return out
