# Referee's independent implementation (ANS-260). Standard library only.
# Monomial = tuple of nonneg ints (exponent vector). Element of V = sorted tuple of monomials.
import itertools
from functools import lru_cache

def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def le(a, b): return all(x <= y for x, y in zip(a, b))
def mass(a): return sum(a)

def sub_monomials(v):
    """all nonzero p <= v, as list"""
    out = []
    for p in itertools.product(*[range(e + 1) for e in v]):
        if any(p):
            out.append(p)
    return out

@lru_cache(maxsize=None)
def mparts(v, maxp=None):
    """multiset partitions of vector v into nonzero parts, parts nonincreasing (lex) and <= maxp"""
    if not any(v):
        return [()]
    res = []
    for p in sub_monomials(v):
        if maxp is not None and p > maxp:
            continue
        for rest in mparts(sub(v, p), p):
            res.append((p,) + rest)
    return res

def direct_interval(x):
    """[0^, x] in V directly: all refinements of x (x = tuple of monomials, units included or not;
    units of x are blocks too). Returns (elements list, index dict, hasse edges list (i,j) with i<.j)."""
    choices = [mparts(B) for B in x]
    S = set()
    for combo in itertools.product(*choices):
        z = tuple(sorted(itertools.chain.from_iterable(combo)))
        S.add(z)
    elems = sorted(S)
    idx = {z: i for i, z in enumerate(elems)}
    edges = set()
    for i, z in enumerate(elems):
        n = len(z)
        seen = set()
        for a in range(n):
            for b in range(a + 1, n):
                key = (z[a], z[b])
                if key in seen: continue
                seen.add(key)
                w = list(z[:a] + z[a + 1:b] + z[b + 1:])
                w.append(add(z[a], z[b]))
                w = tuple(sorted(w))
                j = idx.get(w)
                if j is not None:
                    edges.add((i, j))
    return elems, idx, sorted(edges)

# ---------- poset isomorphism (Hasse DAG) ----------
class G:
    def __init__(self, n, edges):
        self.n = n
        self.out = [[] for _ in range(n)]
        self.inn = [[] for _ in range(n)]
        for i, j in edges:
            self.out[i].append(j); self.inn[j].append(i)
        self.eset = set(edges)

def refine(graphs, colors):
    """joint color refinement. colors: list of lists of ints. returns refined, stable."""
    while True:
        sigs = []
        for g, c in zip(graphs, colors):
            sigs.append([(c[v], tuple(sorted(c[u] for u in g.out[v])), tuple(sorted(c[u] for u in g.inn[v])))
                         for v in range(g.n)])
        allsig = sorted(set(s for ss in sigs for s in ss))
        rel = {s: k for k, s in enumerate(allsig)}
        new = [[rel[s] for s in ss] for ss in sigs]
        if all(len(set(a)) == len(set(b)) for a, b in zip(new, colors)) and \
           len(set(x for a in new for x in a)) == len(set(x for a in colors for x in a)):
            return new
        colors = new

def wl_hash(g):
    c = [0] * g.n
    for _ in range(g.n + 1):
        sig = [hash((c[v], tuple(sorted(c[u] for u in g.out[v])), tuple(sorted(c[u] for u in g.inn[v]))))
               for v in range(g.n)]
        if len(set(sig)) == len(set(c)):
            c = sig; break
        c = sig
    return (g.n, len(g.eset), tuple(sorted(c)))

def _search(g1, g2, c1, c2, collect, out):
    c1, c2 = refine([g1, g2], [c1, c2])
    from collections import Counter
    if Counter(c1) != Counter(c2):
        return False
    cls = Counter(c1)
    if all(v == 1 for v in cls.values()):
        pos2 = {col: v for v, col in enumerate(c2)}
        f = [pos2[c1[v]] for v in range(g1.n)]
        ok = all((f[i], f[j]) in g2.eset for (i, j) in g1.eset)
        if ok:
            out.append(f)
            return not collect
        return False
    target = min((k for k, v in cls.items() if v > 1), key=lambda k: (cls[k], k))
    v = next(i for i in range(g1.n) if c1[i] == target)
    newc = max(max(c1), max(c2)) + 1
    for w in [i for i in range(g2.n) if c2[i] == target]:
        d1 = list(c1); d2 = list(c2)
        d1[v] = newc; d2[w] = newc
        if _search(g1, g2, d1, d2, collect, out) and not collect:
            return True
    return False

def isomorphic(g1, g2):
    if g1.n != g2.n or len(g1.eset) != len(g2.eset):
        return False
    out = []
    return _search(g1, g2, [0] * g1.n, [0] * g2.n, False, out)

def all_isos(g1, g2):
    out = []
    if g1.n == g2.n and len(g1.eset) == len(g2.eset):
        _search(g1, g2, [0] * g1.n, [0] * g2.n, True, out)
    return out

# ---------- canonical forms up to color permutation ----------
def trim(blocks):
    """drop colors unused"""
    n = len(blocks[0])
    used = [c for c in range(n) if any(b[c] for b in blocks)]
    return tuple(tuple(b[c] for c in used) for b in blocks)

def canon(blocks):
    blocks = trim(blocks)
    n = len(blocks[0])
    best = None
    for perm in itertools.permutations(range(n)):
        cand = tuple(sorted(tuple(b[p] for p in perm) for b in blocks))
        if best is None or cand < best:
            best = cand
    return best

def nonunit(m): return sum(m) >= 2

def M_of(blocks):
    """non-unit monomials dividing some block"""
    S = set()
    for B in blocks:
        for p in sub_monomials(B):
            if sum(p) >= 2: S.add(p)
    return S

def connected(blocks):
    k = len(blocks)
    adj = {i: [j for j in range(k) if j != i and sum(min(a, b) for a, b in zip(blocks[i], blocks[j])) >= 2] for i in range(k)}
    seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in adj[i]:
            if j not in seen: seen.add(j); st.append(j)
    return len(seen) == k

def hasse(blocks):
    el, idx, ed = direct_interval(tuple(blocks))
    return G(len(el), ed), el, idx
