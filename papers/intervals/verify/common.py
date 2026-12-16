"""Shared code of the verifier of 'Intervals in the factorization posets'.

Standard library only.  Everything is computed in the non-unit model of the paper
(Lemma 2.1): a lower interval [0, x] of V_lambda is the down-set of the multiset
xbar of non-unit blocks in the universal poset U of finite multisets of non-unit
monomials, ordered by packing.  A monomial is a tuple of exponents (one entry per
colour, all tuples of one object have the same length); an element of U is a
sorted tuple of monomials.

Isomorphisms of finite posets are found by an exact backtracking search over
bijections that map the set of lower covers of every element exactly onto the
set of lower covers of its image (an isomorphism of Hasse diagrams, hence an order
isomorphism).  A colour-refinement hash is used only to restrict the candidates
of each element; equal invariants always give equal hashes, so no isomorphism is
missed, and every accepted map is checked exactly.

The partner enumeration (all lower intervals isomorphic to a given one) uses the
atom graph: see 'candidates'.  The code is adapted from the independent referee
program of the source report ANS-267 (OpenAI Codex), restructured; no file outside
this folder is read.
"""
import collections as co
import functools as ft
import itertools as it
import json
import resource
import sys
import time

sys.setrecursionlimit(20000)
START = time.monotonic()


def emit(name, ok, result):
    """Print one JSON line: check name, verdict, result, seconds, peak RSS (bytes)."""
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":      # Linux reports kilobytes
        peak *= 1024
    print(json.dumps({"check": name, "ok": bool(ok), "result": result,
                      "seconds": round(time.monotonic() - START, 3),
                      "peak_rss_bytes": peak}, sort_keys=True))
    sys.exit(0 if ok else 1)


# ---------------------------------------------------------------- monomials ---
def vec_le(a, b):
    return all(x <= y for x, y in zip(a, b))


def deg(b):
    return sum(b)


def rank(t):
    """Rank of an element of U: sum of (degree - 1)."""
    return sum(sum(b) - 1 for b in t)


def mass(t):
    return sum(map(sum, t))


def clean(t):
    """Drop colours that do not occur and sort."""
    if not t:
        return ()
    cols = [i for i in range(len(t[0])) if any(b[i] for b in t)]
    return tuple(sorted(tuple(b[i] for i in cols) for b in t))


@ft.lru_cache(None)
def canon(t):
    """Canonical form of a multiset of monomials up to renaming the colours."""
    t = clean(t)
    if not t:
        return ()
    k = len(t[0])
    bc = [sum(b) for b in t]
    cc = [sum(b[j] for b in t) for j in range(k)]
    for _ in range(k + len(t)):
        cs = [(cc[j], tuple(sorted((bc[i], b[j]) for i, b in enumerate(t) if b[j])))
              for j in range(k)]
        d = {v: i for i, v in enumerate(sorted(set(cs)))}
        nc = [d[v] for v in cs]
        bs = [(bc[i], tuple(sorted((nc[j], v) for j, v in enumerate(b) if v)))
              for i, b in enumerate(t)]
        d = {v: i for i, v in enumerate(sorted(set(bs)))}
        nb = [d[v] for v in bs]
        if len(set(nc)) == len(set(cc)) and len(set(nb)) == len(set(bc)):
            cc = nc
            break
        cc, bc = nc, nb
    groups = [[j for j in range(k) if cc[j] == c] for c in sorted(set(cc))]
    choices = []
    for g in groups:
        unique = {}
        for p in it.permutations(g):
            key = tuple(tuple(b[j] for b in t) for j in p)
            unique.setdefault(key, p)
        choices.append(tuple(unique.values()))
    return min(tuple(sorted(tuple(b[j] for p in ps for j in p) for b in t))
               for ps in it.product(*choices))


NAMES = "uvwabcdefghijk"


def fmt(t):
    if not t:
        return "{}"
    return "{" + ",".join("".join(NAMES[i] + (str(e) if e > 1 else "")
                                  for i, e in enumerate(b) if e) for b in t) + "}"


def parse(s, names=None):
    """'u3v,u2' -> sorted tuple of exponent vectors; colours in order of NAMES."""
    letters = sorted(set(c for c in s if c.isalpha()), key=NAMES.index)
    names = names or letters
    out = []
    for chunk in s.split(","):
        b = [0] * len(names)
        i = 0
        while i < len(chunk):
            c = chunk[i]
            i += 1
            num = ""
            while i < len(chunk) and chunk[i].isdigit():
                num += chunk[i]
                i += 1
            b[names.index(c)] += int(num or 1)
        out.append(tuple(b))
    return tuple(sorted(out))


# ------------------------------------------------------- the universal poset ---
@ft.lru_cache(None)
def splits(b):
    """The replacements of one monomial b in a lower cover (Lemma 3.1):
    delete it (degree 2), remove one unit (degree >= 3), or split it into two
    non-unit monomials."""
    out = set()
    d = sum(b)
    if d == 2:
        return ((),)
    for j, v in enumerate(b):
        if v:
            a = list(b)
            a[j] -= 1
            out.add((tuple(a),))
    for a in it.product(*(range(v + 1) for v in b)):
        if 2 <= sum(a) <= d - 2:
            c = tuple(v - w for v, w in zip(b, a))
            out.add(tuple(sorted((a, c))))
    return tuple(out)


def lower_covers(t):
    return {tuple(sorted(t[:i] + s + t[i + 1:])) for i, b in enumerate(t) for s in splits(b)}


def wl(lo, up, base, rounds=8):
    c = [hash(x) for x in base]
    for _ in range(rounds):
        c = [hash((c[i], tuple(sorted(c[j] for j in lo[i])), tuple(sorted(c[j] for j in up[i]))))
             for i in range(len(c))]
    return c


class Poset:
    """The down-set of t in U, with lower/upper covers, ranks and WL colours."""

    def __init__(self, t, limit=None):
        t = tuple(sorted(t))
        self.top = t
        seen = {t}
        todo = [t]
        raw = {}
        while todo:
            z = todo.pop()
            lo = lower_covers(z)
            raw[z] = lo
            for q in lo:
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
                    if limit and len(seen) > limit:
                        raise OverflowError
        self.el = sorted(seen, key=lambda z: (rank(z), z))
        self.idx = {z: i for i, z in enumerate(self.el)}
        self.lo = [frozenset(self.idx[z] for z in raw[x]) for x in self.el]
        up = [set() for _ in self.el]
        for i, lo in enumerate(self.lo):
            for j in lo:
                up[j].add(i)
        self.up = [frozenset(u) for u in up]
        self.r = [rank(z) for z in self.el]
        self.colors = wl(self.lo, self.up, [(r, len(l), len(u))
                                            for r, l, u in zip(self.r, self.lo, self.up)])
        self.key = (len(self.el), tuple(sorted(co.Counter(self.colors).items())))

    def __len__(self):
        return len(self.el)

    def simple(self, i):
        return len(self.el[i]) == 1

    def down(self):
        """down[i] = set of indices below or equal to i."""
        d = []
        for i, l in enumerate(self.lo):
            s = {i}
            for j in l:
                s |= d[j]
            d.append(s)
        return d


def isos(p, q, first=False):
    """All order isomorphisms p -> q as tuples f (f[i] = image index)."""
    if p.key != q.key:
        return
    n = len(p.el)
    groups = co.defaultdict(list)
    for j, c in enumerate(q.colors):
        groups[c].append(j)
    mapping = {}
    used = set()
    order = sorted(range(n), key=lambda i: (p.r[i], len(groups[p.colors[i]]), -len(p.up[i])))

    def rec(k):
        if k == n:
            yield tuple(mapping[i] for i in range(n))
            return
        i = order[k]
        need = frozenset(mapping[j] for j in p.lo[i])
        for j in groups[p.colors[i]]:
            if j not in used and q.lo[j] == need:
                mapping[i] = j
                used.add(j)
                yield from rec(k + 1)
                used.remove(j)
                del mapping[i]
    g = rec(0)
    if first:
        ans = next(g, None)
        if ans is not None:
            yield ans
    else:
        yield from g


def iso_exists(p, q):
    return next(isos(p, q, first=True), None) is not None


def compose(f, g):
    """(f o g)[i] = f[g[i]]."""
    return tuple(f[g[i]] for i in range(len(g)))


def good(p, q, f):
    """f maps simple elements to simple elements and non-simple to non-simple."""
    return all((len(z) == 1) == (len(q.el[f[i]]) == 1) for i, z in enumerate(p.el))


def bad_elements(p, q, f):
    return [i for i, z in enumerate(p.el) if (len(z) == 1) != (len(q.el[f[i]]) == 1)]


def twin_eligible(p, q, f):
    """Every bad element i lies in a twin pair {i, j} (equal lower covers, rank >= 2)
    whose other member j is bad as well (the conclusion of Theorem A)."""
    for i in bad_elements(p, q, f):
        js = [j for j in range(len(p.el)) if j != i and p.r[j] >= 2 and p.lo[j] == p.lo[i]]
        if len(js) != 1:
            return False
        j = js[0]
        if (len(p.el[j]) == 1) == (len(q.el[f[j]]) == 1):
            return False
    return True


# ---------------------------------------------------------- partner search ---
@ft.lru_cache(None)
def atoms(b):
    """Degree-two divisors of a monomial."""
    return frozenset(a for a in it.product(*(range(min(2, v) + 1) for v in b)) if sum(a) == 2)


def graph_atoms(t):
    return frozenset().union(*(atoms(b) for b in t)) if t else frozenset()


def graph_canon(edges):
    ed = clean(tuple(edges))
    k = len(ed[0]) if ed else 0
    todo = set(range(k))
    parts = []
    while todo:
        comp = {min(todo)}
        changed = True
        while changed:
            changed = False
            for e in ed:
                supp = {i for i, v in enumerate(e) if v}
                if supp & comp and not supp <= comp:
                    comp |= supp
                    changed = True
        todo -= comp
        parts.append(canon(tuple(e for e in ed if any(e[i] for i in comp))))
    out = []
    offset = 0
    total = sum(len(p[0]) for p in parts)
    for p in sorted(parts):
        k = len(p[0])
        out.extend((0,) * offset + b + (0,) * (total - offset - k) for b in p)
        offset += k
    return tuple(sorted(out))


@ft.lru_cache(None)
def graphs(a):
    """All graphs with loops (u^2 = loop at u, uv = edge), exactly a edges, no
    isolated vertex, up to isomorphism; grown one edge at a time."""
    gs = {()}
    for _ in range(a):
        nxt = set()
        for g in gs:
            k = len(g[0]) if g else 0
            for i in range(k + 1):
                for j in range(i, k + 2):
                    if j == k + 1 and i != k:
                        continue
                    kk = max(k, j + 1)
                    e = [0] * kk
                    e[i] += 1
                    e[j] += 1
                    gg = tuple(b + (0,) * (kk - k) for b in g)
                    if tuple(e) not in gg:
                        nxt.add(graph_canon(gg + (tuple(e),)))
        gs = nxt
    return tuple(sorted(gs))


def graphs_bruteforce(a):
    """Cross-check of graphs(a): all a-subsets of the edges on v <= 2a vertices
    that cover every vertex, canonicalised."""
    out = set()
    for v in range(1, 2 * a + 1):
        edges = []
        for i in range(v):
            for j in range(i, v):
                e = [0] * v
                e[i] += 1
                e[j] += 1
                edges.append(tuple(e))
        for sub in it.combinations(edges, a):
            if all(any(e[i] for e in sub) for i in range(v)):
                out.add(graph_canon(sub))
    return out


def candidates(r, a):
    """Every multiset t of non-unit monomials of rank r whose atom set has exactly a
    elements, up to renaming colours.  Exhaustive: an isomorphism of lower intervals
    preserves rank and the number of atoms; every colour of t occurs in an atom;
    a colour with exponent >= 2 in some block carries a loop; blocks have degree
    <= r + 1."""
    for g in graphs(a):
        k = len(g[0])
        aset = set(g)
        ms = []
        for b in it.product(*(range(r + 2) if any(e[j] == 2 for e in g) else range(2)
                              for j in range(k))):
            if 2 <= sum(b) <= r + 1 and atoms(b) <= aset:
                ms.append(b)
        ms.sort(key=lambda b: (sum(b), b))
        bits = {e: 1 << i for i, e in enumerate(g)}
        masks = [sum(bits[e] for e in atoms(b)) for b in ms]
        goal = (1 << a) - 1
        seen = set()

        def rec(rem, start, t, mask):
            if not rem:
                if mask == goal:
                    c = canon(t)
                    if c not in seen:
                        seen.add(c)
                        yield c
                return
            for i in range(start, len(ms)):
                w = sum(ms[i]) - 1
                if w > rem:
                    break
                yield from rec(rem - w, i, t + (ms[i],), mask | masks[i])
        yield from rec(r, 0, (), 0)


def partners(p):
    """All (t, Poset(t)) with Poset(t) isomorphic to p, t up to renaming colours."""
    out = []
    a = len(graph_atoms(p.top))
    for t in candidates(rank(p.top), a):
        try:
            q = Poset(t, limit=len(p.el))
        except OverflowError:
            continue
        if q.key == p.key and iso_exists(p, q):
            out.append((t, q))
    return out


# -------------------------------------------------------- types and N ---------
def intparts(n, low=1):
    if n == 0:
        yield ()
    for j in range(low, n + 1):
        for p in intparts(n - j, j):
            yield (j,) + p


def tops_mass(bound):
    """Every multiset of non-unit monomials of total degree <= bound, up to renaming
    colours (including the empty multiset)."""
    yield ()
    for n in range(2, bound + 1):
        seen = set()
        for lam in intparts(n):
            ms = sorted(b for b in it.product(*(range(e + 1) for e in lam)) if sum(b) >= 2)

            def rec(rem, start, t):
                if not any(rem):
                    yield t
                    return
                for i in range(start, len(ms)):
                    b = ms[i]
                    if vec_le(b, rem):
                        yield from rec(tuple(e - v for e, v in zip(rem, b)), i, t + (b,))
            for t in rec(lam, 0, ()):
                c = canon(t)
                if c not in seen:
                    seen.add(c)
                    yield c


def nf(t):
    """The normal form N (Section 5): split every R2-splittable block
    u^k v^e (k in {3,4}, e <= 1, all other blocks of u-degree <= 1) into
    {u^2, u^(k-1) v^e}; then replace every isolated block of shape (2,1)
    (no common degree-two divisor with another block) u^2 v by {u^2, uv}."""
    out = []
    for i, b in enumerate(t):
        d = sum(b)
        high = [j for j, v in enumerate(b) if v in (3, 4) and d - v in (0, 1)]
        if high and all(c[high[0]] <= 1 for h, c in enumerate(t) if h != i):
            j = high[0]
            a = [0] * len(b)
            a[j] = 2
            c = list(b)
            c[j] -= 1
            out.extend((tuple(a), tuple(c)))
        else:
            out.append(b)
    t = tuple(out)
    out = []
    for i, b in enumerate(t):
        if sorted(v for v in b if v) == [1, 2] and all(not atoms(b) & atoms(c)
                                                       for h, c in enumerate(t) if h != i):
            j = b.index(2)
            a = [0] * len(b)
            a[j] = 2
            c = list(b)
            c[j] -= 1
            out.extend((tuple(a), tuple(c)))
        else:
            out.append(b)
    return canon(tuple(out))


def components(t):
    """Connected components of the blocks (edge = common degree-two divisor)."""
    n = len(t)
    comp = list(range(n))

    def find(i):
        while comp[i] != i:
            comp[i] = comp[comp[i]]
            i = comp[i]
        return i
    for i in range(n):
        for j in range(i + 1, n):
            if atoms(t[i]) & atoms(t[j]):
                comp[find(i)] = find(j)
    groups = co.defaultdict(list)
    for i in range(n):
        groups[find(i)].append(t[i])
    return [tuple(sorted(g)) for g in groups.values()]


# ------------------------------------------- monomial-induced isomorphisms -----
class MonoPoset:
    """M(t) with divisibility, labelled by degree, multiplicity as a block and |V_b|."""

    def __init__(self, t):
        self.top = t
        ms = set()
        for b in t:
            ms.update(c for c in it.product(*(range(v + 1) for v in b)) if sum(c) >= 2)
        self.el = sorted(ms, key=lambda b: (sum(b), b))
        self.idx = {b: i for i, b in enumerate(self.el)}
        self.lo = [frozenset(j for j, c in enumerate(self.el)
                             if sum(c) == sum(b) - 1 and vec_le(c, b)) for b in self.el]
        up = [set() for _ in self.el]
        for i, l in enumerate(self.lo):
            for j in l:
                up[j].add(i)
        self.up = [frozenset(u) for u in up]
        self.r = [sum(b) - 1 for b in self.el]
        self.ideals = [Poset((b,)).el for b in self.el]
        self.labels = [(sum(b), t.count(b), len(self.ideals[i])) for i, b in enumerate(self.el)]
        self.colors = wl(self.lo, self.up, self.labels)
        self.key = (len(self.el), tuple(sorted(co.Counter(self.colors).items())))


def _sums_ok(p, q, f):
    for i, zs in enumerate(p.ideals):
        b = q.el[f[i]]
        for z in zs:
            image = [q.el[f[p.idx[c]]] for c in z]
            if any(sum(c[j] for c in image) > b[j] for j in range(len(b))):
                return False
    return True


def findpsi(p, q):
    """A bijection psi: M(x) -> M(y) satisfying conditions (a) and (b) of Theorem I,
    or None.  Searched among label-preserving isomorphisms of the divisibility
    posets (necessary conditions); (a) is then checked in both directions on every
    single-block interval V_b, and (b) is the multiplicity label."""
    for f in isos(p, q):
        if any(p.labels[i] != q.labels[f[i]] for i in range(len(f))):
            continue
        g = [0] * len(f)
        for i, j in enumerate(f):
            g[j] = i
        if _sums_ok(p, q, f) and _sums_ok(q, p, tuple(g)):
            return f
    return None
