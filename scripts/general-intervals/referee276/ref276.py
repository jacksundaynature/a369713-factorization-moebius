"""REF276: independent checks of ANS-276 (referee's own code; standard library only).
Values are positive integers (vector examples are encoded faithfully into integers).
Interval elements are computed as the brackets [z] of the families z in D (Lemma 1.1),
and, for small cases, also directly from the definition (merging two entries)."""
from collections import Counter, defaultdict
from itertools import combinations, product
import sys


def key(ms):
    return tuple(sorted(ms))


def msub(a, b):
    c = Counter(a)
    c.subtract(Counter(b))
    assert min(c.values(), default=0) >= 0
    return key(c.elements())


def contains(big, small):
    cb = Counter(big)
    return all(cb[x] >= n for x, n in Counter(small).items())


def subms_with_sum(cnt, vals, i, target, cur):
    """submultisets of Counter cnt (over sorted distinct vals[i:]) with sum target"""
    if target == 0:
        yield tuple(cur)
        return
    if i == len(vals):
        return
    v = vals[i]
    m = cnt[v]
    for t in range(min(m, target // v), -1, -1):
        cur.extend([v] * t)
        yield from subms_with_sum(cnt, vals, i + 1, target - t * v, cur)
        del cur[len(cur) - t:]


def realizations(W, y):
    """all realizations (sorted tuple of sorted classes, singletons included)"""
    W = key(W)
    y = sorted(y, reverse=True)
    if sum(W) != sum(y):
        return []
    out = set()

    def rec(j, cnt, acc, prev):
        if j == len(y):
            if sum(cnt.values()) == 0:
                out.add(key(acc))
            return
        vals = sorted(v for v in cnt if cnt[v] > 0)
        for cl in subms_with_sum(cnt, vals, 0, y[j], []):
            if not cl:
                continue
            cl = key(cl)
            if j > 0 and y[j] == y[j - 1] and cl < prev:
                continue
            for v in cl:
                cnt[v] -= 1
            rec(j + 1, cnt, acc + [cl], cl)
            for v in cl:
                cnt[v] += 1
    rec(0, Counter(W), [], None)
    return sorted(out)


def nontriv(R):
    return key(c for c in R if len(c) >= 2)


def all_subms(ms):
    cnt = Counter(ms)
    items = sorted(cnt)
    for ks in product(*[range(cnt[i] + 1) for i in items]):
        out = []
        for i, k in zip(items, ks):
            out += [i] * k
        yield tuple(out)


def groups_M(reals):
    M = set()
    for R in reals:
        for cl in R:
            if len(cl) >= 2:
                for s in all_subms(cl):
                    if len(s) >= 2:
                        M.add(s)
    return M


_FAM = {}


def multiset_partitions(ms):
    """multiset partitions of the sorted tuple ms (as sorted tuples of sorted tuples)"""
    if ms in _FAM:
        return _FAM[ms]
    if not ms:
        return {()}
    first = ms[0]
    rest = ms[1:]
    out = set()
    for s in set(all_subms(rest)):
        part = key((first,) + s)
        rem = msub(rest, s)
        for p in multiset_partitions(rem):
            out.add(key(p + (part,)))
    _FAM[ms] = out
    return out


_FIN = {}


def families_in(E):
    """all families (possibly empty) of groups (>=2 elements) whose content is contained in E"""
    if E in _FIN:
        return _FIN[E]
    out = set()
    for S in set(all_subms(E)):
        for p in multiset_partitions(S):
            if all(len(g) >= 2 for g in p):
                out.add(p)
    _FIN[E] = out
    return out


class Pair:
    def __init__(self, W, y, reals=None):
        self.W = key(W)
        self.y = key(y)
        self.reals = realizations(self.W, self.y) if reals is None else reals
        self.rho = len(self.reals)
        self.M = groups_M(self.reals)
        ws = set(self.W)
        self.sumfree = all(sum(g) not in ws for g in self.M)
        good = {sum(c) for R in self.reals for c in R if len(c) >= 2}
        self.reduced = bool(self.reals) and all(t in good for t in self.y)

    def D(self):
        if hasattr(self, '_D'):
            return self._D
        out = set()
        for R in self.reals:
            per = [sorted(families_in(c)) for c in R if len(c) >= 2]
            for combo in product(*per):
                fam = []
                for f in combo:
                    fam += list(f)
                out.add(key(fam))
        self._D = out
        return out

    def bracket(self, z):
        C = []
        for g in z:
            C += list(g)
        return key(list(msub(self.W, key(C))) + [sum(g) for g in z])

    def elements(self):
        if not hasattr(self, '_E'):
            self._E = {self.bracket(z) for z in self.D()}
        return self._E

    def size(self):
        return len(self.elements())

    def value_injective(self):
        return len(self.elements()) == len(self.D())


def direct_interval(W, y):
    """the interval [W,y] from the definition: merge two entries; returns (elements, covers-down)"""
    W = key(W)
    y = key(y)
    reach = {W}
    fr = [W]
    ups = {}
    while fr:
        nf = []
        for Z in fr:
            s = set()
            for i, j in combinations(range(len(Z)), 2):
                Z2 = key(Z[:i] + Z[i + 1:j] + Z[j + 1:] + (Z[i] + Z[j],))
                s.add(Z2)
            ups[Z] = s
            for Z2 in s:
                if Z2 not in reach:
                    reach.add(Z2)
                    nf.append(Z2)
        fr = nf
    down = defaultdict(set)
    for Z, s in ups.items():
        for Z2 in s:
            down[Z2].add(Z)
    ok = {y}
    st = [y]
    while st:
        Z = st.pop()
        for Z0 in down[Z]:
            if Z0 not in ok:
                ok.add(Z0)
                st.append(Z0)
    dn = {Z: {Z0 for Z0 in down[Z] if Z0 in ok} for Z in ok}
    return ok, dn


class Poset:
    """graded poset given by elements and lower covers"""
    def __init__(self, elems, dn, nW):
        self.elems = sorted(elems, key=lambda Z: (nW - len(Z), Z))
        self.idx = {Z: i for i, Z in enumerate(self.elems)}
        self.rank = [nW - len(Z) for Z in self.elems]
        self.dn = [set(self.idx[x] for x in dn[Z]) for Z in self.elems]
        self.up = [set() for _ in self.elems]
        for i, s in enumerate(self.dn):
            for j in s:
                self.up[j].add(i)

    def size(self):
        return len(self.elems)

    def rank_sizes(self):
        return tuple(sorted(Counter(self.rank).items()))

    def wl(self, rounds=4):
        col = [(self.rank[i], len(self.up[i]), len(self.dn[i])) for i in range(self.size())]
        for _ in range(rounds):
            col = [(col[i], tuple(sorted(col[j] for j in self.dn[i])),
                    tuple(sorted(col[j] for j in self.up[i]))) for i in range(self.size())]
            m = {c: k for k, c in enumerate(sorted(set(col)))}
            col = [m[c] for c in col]
        return col


def poset_of(W, y):
    e, dn = direct_interval(W, y)
    return Poset(e, dn, len(W))


def iso(P, Q):
    """one isomorphism of graded posets (covers), or None; exact backtracking"""
    n = P.size()
    if n != Q.size() or P.rank_sizes() != Q.rank_sizes():
        return None
    # joint WL colouring
    cp = [(P.rank[i], len(P.up[i]), len(P.dn[i])) for i in range(n)]
    cq = [(Q.rank[i], len(Q.up[i]), len(Q.dn[i])) for i in range(n)]
    for _ in range(4):
        allc = sorted(set(cp) | set(cq), key=repr)
        m = {c: k for k, c in enumerate(allc)}
        cp2 = [(m[cp[i]], tuple(sorted(m[cp[j]] for j in P.dn[i])), tuple(sorted(m[cp[j]] for j in P.up[i]))) for i in range(n)]
        cq2 = [(m[cq[i]], tuple(sorted(m[cq[j]] for j in Q.dn[i])), tuple(sorted(m[cq[j]] for j in Q.up[i]))) for i in range(n)]
        cp, cq = cp2, cq2
    if sorted(map(repr, cp)) != sorted(map(repr, cq)):
        return None
    byc = defaultdict(list)
    for j in range(n):
        byc[repr(cq[j])].append(j)
    cand = [byc[repr(cp[i])] for i in range(n)]
    m = [-1] * n
    used = [False] * n
    sys.setrecursionlimit(100000)

    def rec(i):
        if i == n:
            return True
        for j in cand[i]:
            if used[j]:
                continue
            if all(m[d] in Q.dn[j] for d in P.dn[i]):
                m[i] = j
                used[j] = True
                if rec(i + 1):
                    return True
                used[j] = False
                m[i] = -1
        return False
    if not rec(0):
        return None
    # verify: covers map exactly (lower covers of equal size, all mapped in => equal; also check up)
    for i in range(n):
        assert {m[d] for d in P.dn[i]} == Q.dn[m[i]]
    return m


# ---------- Definition 5.1 ----------
def type_G_groups(u, k, v):
    """groups g subset of G=u^k v^eps, |g|>=2, g != uv"""
    out = set()
    G = (u,) * k + ((v,) if v is not None else ())
    for s in all_subms(key(G)):
        if len(s) >= 2 and not (v is not None and key(s) == key((u, v))):
            out.add(key(s))
    return out


def candidates(P):
    """groups u^k v^eps (k in 3,4) that are classes of the first realization"""
    out = set()
    for cl in P.reals[0]:
        c = Counter(cl)
        if len(c) > 2:
            continue
        for u, k in c.items():
            if k not in (3, 4):
                continue
            rest = [x for x in c if x != u]
            if not rest:
                out.add((u, k, None))
            elif c[rest[0]] == 1:
                out.add((u, k, rest[0]))
    return sorted(out, key=repr)


def Gof(u, k, v):
    return key((u,) * k + ((v,) if v is not None else ()))


def c1(P, u, k, v):
    G = Gof(u, k, v)
    for R in P.reals:
        if G not in R:
            return False
        rest = list(R)
        rest.remove(G)
        if any(Counter(c)[u] >= 2 for c in rest):
            return False
    return True


def c2(P, u, k, v, M=None):
    M = P.M if M is None else M
    T = type_G_groups(u, k, v)
    sT = {sum(g) for g in T}
    return all(sum(g) not in sT for g in M if g not in T)


def replace(W, y, groups):
    W = list(W)
    y = list(y)
    for (u, k, v) in groups:
        b = u * k + (v or 0)
        W.append(u)
        y.remove(b)
        y += [2 * u, b - u]
    return key(W), key(y)


def c3(P2, u, k, v):
    a = key((u, u))
    bb = Gof(u, k - 1, v)
    T = type_G_groups(u, k, v)
    for R in P2.reals:
        rest = list(R)
        for x in (a, bb):
            if x not in rest:
                return False
            rest.remove(x)
        if any(Counter(c)[u] >= 2 for c in rest):
            return False
    sT = {sum(g) for g in P2.M if g in T}
    return all(sum(g) not in sT for g in P2.M if g not in T)
