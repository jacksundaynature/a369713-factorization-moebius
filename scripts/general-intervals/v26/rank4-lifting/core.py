"""Independent core library for the R1 referee check (review of ANS-351).

Written from the definitions of paper.md Section 1 and [P5] (packing model U).
Values are positive integers.  A group is a sorted tuple of values (>=2 entries),
a family is a sorted tuple of groups.  Nothing here is copied from Codex scripts.
"""
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict


def msub(a, b):
    """multiset difference a-b of sorted tuples (b must be contained in a)."""
    c = Counter(a)
    c.subtract(Counter(b))
    assert min(c.values(), default=0) >= 0
    return tuple(sorted(c.elements()))


def mcontains(a, b):
    ca, cb = Counter(a), Counter(b)
    return all(ca[k] >= v for k, v in cb.items())


def submultisets(E, minsize=2):
    """distinct sub-multisets of sorted tuple E with size >= minsize"""
    out = set()
    n = len(E)
    for k in range(minsize, n + 1):
        for idx in combinations(range(n), k):
            out.add(tuple(E[i] for i in idx))
    return out


@lru_cache(maxsize=None)
def subfamilies(E):
    """all families (sorted tuples of groups) whose content is contained in E"""
    res = {()}
    for g in submultisets(E):
        rest = msub(E, g)
        for f in subfamilies(rest):
            res.add(tuple(sorted(f + (g,))))
    return frozenset(res)


def content(f):
    return tuple(sorted(v for g in f for v in g))


def rank(f):
    return sum(len(g) - 1 for g in f)


def qval(f):
    return (content(f), tuple(sorted(sum(g) for g in f)))


def lower_covers(f):
    """set of lower covers of the formal family f in U ([P5] Lemma 3.1)."""
    out = set()
    f = list(f)
    seen = set()
    for i, G in enumerate(f):
        if G in seen:
            continue
        seen.add(G)
        rest = f[:i] + f[i + 1:]
        n = len(G)
        if n == 2:
            out.add(tuple(sorted(rest)))
        if n >= 3:
            for v in set(G):
                out.add(tuple(sorted(rest + [msub(G, (v,))])))
        if n >= 4:
            for k in range(2, n - 1):
                for idx in combinations(range(n), k):
                    g = tuple(G[j] for j in idx)
                    h = msub(G, g)
                    out.add(tuple(sorted(rest + [g, h])))
    return out


def upper_covers(f, colours):
    """upper covers of f in U using only the given colours."""
    out = set()
    f = list(f)
    cols = sorted(set(colours))
    # add a pair
    for i, a in enumerate(cols):
        for b in cols[i:]:
            out.add(tuple(sorted(f + [(a, b)])))
    seen = set()
    for i, G in enumerate(f):
        if G in seen:
            continue
        seen.add(G)
        rest = f[:i] + f[i + 1:]
        for v in cols:
            out.add(tuple(sorted(rest + [tuple(sorted(G + (v,)))])))
    for i in range(len(f)):
        for j in range(i + 1, len(f)):
            rest = [f[k] for k in range(len(f)) if k != i and k != j]
            out.add(tuple(sorted(rest + [tuple(sorted(f[i] + f[j]))])))
    return out


def packs(f, g):
    """does family f pack into family g (members of f distributed over members of g)."""
    f = sorted(f, key=len, reverse=True)
    caps = [Counter(G) for G in g]

    def rec(i):
        if i == len(f):
            return True
        m = Counter(f[i])
        tried = set()
        for c in caps:
            key = tuple(sorted(c.items()))
            if key in tried:
                continue
            tried.add(key)
            if all(c[k] >= v for k, v in m.items()):
                c.subtract(m)
                ok = rec(i + 1)
                c.update(m)
                if ok:
                    return True
        return False
    return rec(0)


# ---------------------------------------------------------------- presentations

def set_partitions_min2(W):
    """yield partitions of the multiset W (sorted tuple) into classes of size>=2,
    as sorted tuples of sorted tuples (deduplicated by caller)."""
    W = list(W)
    n = len(W)

    def rec(rem, acc):
        if not rem:
            yield tuple(sorted(acc))
            return
        first = rem[0]
        others = rem[1:]
        m = len(others)
        for k in range(1, m + 1):
            for idx in combinations(range(m), k):
                cls = (first,) + tuple(others[i] for i in idx)
                left = [others[i] for i in range(m) if i not in idx]
                if len(left) == 1:
                    continue
                yield from rec(left, acc + [tuple(sorted(cls))])
    seen = set()
    for p in rec(W, []):
        if p not in seen:
            seen.add(p)
            yield p


def realizations(W, y):
    """all realizations of y by W (all classes; sum-free reduced => classes >=2)."""
    out = []
    ys = tuple(sorted(y))
    for p in set_partitions_min2(W):
        if tuple(sorted(sum(c) for c in p)) == ys:
            out.append(p)
    return out


def all_partitions_any(W, y):
    """realizations allowing singleton classes (to test reducedness/sum-free honestly)."""
    W = list(W)
    ys = Counter(y)
    res = set()

    def rec(rem, acc):
        if not rem:
            if Counter(sum(c) for c in acc) == ys:
                res.add(tuple(sorted(tuple(sorted(c)) for c in acc)))
            return
        first = rem[0]
        others = rem[1:]
        m = len(others)
        for k in range(0, m + 1):
            for idx in combinations(range(m), k):
                cls = (first,) + tuple(others[i] for i in idx)
                if sum(cls) not in ys:
                    continue
                left = [others[i] for i in range(m) if i not in idx]
                rec(left, acc + [cls])
    rec(W, [])
    return sorted(res)


class Pres:
    """A reduced sum-free presentation (W,y) with its diagram D -> P."""

    def __init__(self, W, y, check=True):
        self.W = tuple(sorted(W))
        self.y = tuple(sorted(y))
        reals_any = all_partitions_any(self.W, self.y)
        self.ok = True
        # drop singleton classes from the family view
        self.reals = sorted(set(tuple(c for c in p if len(c) >= 2) for p in reals_any))
        M = set()
        for p in reals_any:
            for c in p:
                if len(c) >= 2:
                    M |= submultisets(c)
        self.M = M
        Wset = set(self.W)
        if any(sum(g) in Wset for g in M):
            self.ok = False
            return
        # reduced: every entry of y is the sum of a class of size>=2 of some realization
        for p in reals_any:
            if any(len(c) == 1 for c in p):
                self.ok = False   # impossible when sum-free, kept as a guard
                return
        self.rank = len(self.W) - len(self.y)
        D = set()
        for R in self.reals:
            parts = [subfamilies(c) for c in R]
            acc = {()}
            for S in parts:
                acc = {tuple(sorted(a + s)) for a in acc for s in S}
            D |= acc
        self.D = D
        self.LC = {f: lower_covers(f) for f in D}
        for f in D:
            assert self.LC[f] <= D
        self.q = {f: qval(f) for f in D}
        fib = defaultdict(list)
        for f in D:
            fib[self.q[f]].append(f)
        self.fib = dict(fib)
        self.P = sorted(fib, key=lambda Z: (len(Z[0]) - len(Z[1]), Z))
        self.idx = {Z: i for i, Z in enumerate(self.P)}
        self.prank = [len(Z[0]) - len(Z[1]) for Z in self.P]
        lc = [set() for _ in self.P]
        for f in D:
            i = self.idx[self.q[f]]
            for h in self.LC[f]:
                lc[i].add(self.idx[self.q[h]])
        self.plc = [frozenset(s) for s in lc]
        uc = [set() for _ in self.P]
        for i, s in enumerate(self.plc):
            for j in s:
                uc[j].add(i)
        self.puc = [frozenset(s) for s in uc]
        # down-set sizes
        down = []
        for i in range(len(self.P)):
            s = set(self.plc[i])
            for j in self.plc[i]:
                s |= down[j]
            down.append(s)
        self.down = down
        up = [None] * len(self.P)
        for i in reversed(range(len(self.P))):
            s = set(self.puc[i])
            for j in self.puc[i]:
                s |= up[j]
            up[i] = s
        self.up = up
        self.sig = [(self.prank[i], len(self.plc[i]), len(self.puc[i]), len(down[i]), len(up[i]),
                     tuple(sorted(len(self.plc[j]) for j in self.plc[i])),
                     tuple(sorted(len(self.puc[j]) for j in self.puc[i])))
                    for i in range(len(self.P))]
        # colour refinement (1-dim Weisfeiler-Leman on the Hasse diagram) for pruning
        col = list(self.sig)
        for _ in range(4):
            col = [hash((col[i], tuple(sorted(col[j] for j in self.plc[i])),
                         tuple(sorted(col[j] for j in self.puc[i])))) for i in range(len(self.P))]
        self.sig = [(self.sig[i], col[i]) for i in range(len(self.P))]
        self.inv = (len(self.P), tuple(sorted(self.sig)))
        self.value_injective = (len(D) == len(self.P))


def isomorphisms(A, B, limit=None):
    """enumerate order isomorphisms of the intervals P(A) -> P(B) as lists."""
    if A.inv != B.inv:
        return
    n = len(A.P)
    # static order: an element right after all its lower covers; atoms chosen greedily
    # so that upper elements get closed early (prunes failing branches quickly)
    order = []
    done = set()
    atoms = [i for i in range(n) if A.prank[i] == 1]
    rest_atoms = set(atoms)
    bottom = [i for i in range(n) if A.prank[i] == 0]
    order += bottom
    done |= set(bottom)
    pending_hi = set(i for i in range(n) if A.prank[i] >= 2)
    while len(order) < n:
        progress = True
        while progress:
            progress = False
            for i in sorted(pending_hi, key=lambda i: (A.prank[i], i)):
                if A.plc[i] <= done:
                    order.append(i); done.add(i); pending_hi.discard(i); progress = True
                    break
        if len(order) >= n:
            break
        # pick the atom that completes the most pending elements' lower covers
        def score(a):
            return sum(1 for i in pending_hi if a in A.down[i] and len((A.down[i] & rest_atoms) - {a}) == 0)
        a = max(sorted(rest_atoms), key=lambda a: (score(a), sum(1 for i in pending_hi if a in A.down[i])))
        order.append(a); done.add(a); rest_atoms.discard(a)
    bysig = defaultdict(list)
    for j in range(n):
        bysig[B.sig[j]].append(j)
    img = [-1] * n
    used = [False] * n
    cnt = [0]

    def rec(k):
        if limit is not None and cnt[0] >= limit:
            return
        if k == n:
            cnt[0] += 1
            yield list(img)
            return
        x = order[k]
        want = frozenset(img[l] for l in A.plc[x])
        for yv in bysig[A.sig[x]]:
            if used[yv]:
                continue
            if B.plc[yv] != want:
                continue
            img[x] = yv
            used[yv] = True
            yield from rec(k + 1)
            used[yv] = False
            img[x] = -1
            if limit is not None and cnt[0] >= limit:
                return
    yield from rec(0)


def is_isomorphic(A, B):
    for _ in isomorphisms(A, B, limit=1):
        return True
    return False


def lift(A, B, beta):
    """try to lift beta: P(A)->P(B) to D(A)->D(B).  Returns dict or None.
    Uses Theorem 9.41(1): a family is determined by its value and its lower covers,
    but we do NOT rely on it: we search all candidates in the fibre (backtracking)."""
    fams = sorted(A.D, key=lambda f: (rank(f), f))
    alpha = {}
    usedB = set()

    def rec(k):
        if k == len(fams):
            return True
        f = fams[k]
        Z = B.P[beta[A.idx[A.q[f]]]]
        want = frozenset(alpha[h] for h in A.LC[f])
        for g in B.fib[Z]:
            if g in usedB:
                continue
            if frozenset(B.LC[g]) != want:
                continue
            alpha[f] = g
            usedB.add(g)
            if rec(k + 1):
                return True
            usedB.discard(g)
            del alpha[f]
        return False
    import sys
    sys.setrecursionlimit(100000)
    if len(A.D) != len(B.D):
        return None
    return dict(alpha) if rec(0) else None


# ---------------------------------------------------------------- marks
_DELTA = None


def delta_pres():
    global _DELTA
    if _DELTA is None:
        _DELTA = Pres((1, 3, 3, 3, 5), (6, 9))
    return _DELTA


def sub_pres_of(A, i):
    """Proposition 9.40: the pair (C,s) of the element i of P(A)."""
    C, s = A.P[i]
    # remove unmerged values: entries of x that are values of W
    x = list(s) + list(msub(A.W, C))
    # (C,s): C content, s sums of merged values
    return Pres(C, s)


def marks(A):
    """dict: rank-3 element index t of type Delta -> index of its mark atom."""
    out = {}
    Dl = delta_pres()
    for t in range(len(A.P)):
        if A.prank[t] != 3:
            continue
        reps = A.fib[A.P[t]]
        if len(reps) != 2:
            continue
        # lower interval of t
        down = sorted(A.down[t] | {t})
        if len(down) != 11:
            continue
        S = sub_pres_of(A, t)
        if not is_isomorphic(S, Dl):
            continue
        # smaller branch: representative with fewer families below it
        def dsize(f):
            return sum(1 for g in A.D if packs(g, f))
        a, b = reps
        small = a if dsize(a) < dsize(b) else b
        assert dsize(small) == 6
        cov = A.LC[small]
        atoms = [g for g in A.D if rank(g) == 1 and packs(g, small)]
        assert len(atoms) == 2
        mk = [g for g in atoms if sum(1 for h in cov if packs(g, h)) == 1]
        assert len(mk) == 1
        out[t] = A.idx[A.q[mk[0]]]
    return out


def preserves_marks(A, B, beta, mA=None, mB=None):
    mA = marks(A) if mA is None else mA
    mB = marks(B) if mB is None else mB
    for t, m in mA.items():
        bt = beta[t]
        if bt not in mB:
            return False  # should not happen: type Delta is intrinsic
        if beta[m] != mB[bt]:
            return False
    return True
