# ANS-262 referee: independent implementation (stdlib only). Does not import any
# code of REQ-257/259/260/261.
# Monomial = tuple of exponents over a fixed list of k colours.
# Element of the universal poset U = sorted tuple of non-unit monomials.
import itertools
from functools import lru_cache

def deg(E): return sum(E)
def sub(E, F): return tuple(a - b for a, b in zip(E, F))
def add(E, F): return tuple(a + b for a, b in zip(E, F))
def le(D, E): return all(a <= b for a, b in zip(D, E))

@lru_cache(maxsize=None)
def nonunit_divisors(E):
    rng = [range(e + 1) for e in E]
    out = [d for d in itertools.product(*rng) if sum(d) >= 2]
    out.sort(reverse=True)
    return tuple(out)

@lru_cache(maxsize=None)
def subconfigs(E):
    """all multisets (sorted tuples) of non-unit monomials with sum <= E"""
    divs = nonunit_divisors(E)
    res = []
    def rec(start, rem, cur):
        res.append(tuple(sorted(cur)))
        for i in range(start, len(divs)):
            d = divs[i]
            if le(d, rem):
                cur.append(d)
                rec(i, sub(rem, d), cur)
                cur.pop()
    rec(0, E, [])
    return tuple(set(res))

def downset(xbar):
    """all z with pack(z, xbar)"""
    out = set()
    for combo in itertools.product(*[subconfigs(E) for E in xbar]):
        z = []
        for c in combo: z.extend(c)
        out.add(tuple(sorted(z)))
    return out

def spl(E):
    """replacements of E by a lower cover piece (list of tuples of monomials)"""
    d = deg(E)
    if d == 2:
        return [()]
    res = set()
    k = len(E)
    for c in range(k):
        if E[c] >= 1:
            e = list(E); e[c] -= 1
            res.add((tuple(e),))
    for P in nonunit_divisors(E):
        Q = sub(E, P)
        if sum(Q) >= 2:
            res.add(tuple(sorted((P, Q))))
    return [r for r in res]

def lower_covers(z):
    out = set()
    for i, E in enumerate(z):
        if i > 0 and z[i - 1] == E: continue
        rest = list(z[:i]) + list(z[i + 1:])
        for s in spl(E):
            out.add(tuple(sorted(rest + list(s))))
    return out

def rank(z): return sum(deg(E) - 1 for E in z)

def pack(z, w):
    """exists f: z -> w with fibre sums <= targets"""
    z = sorted(z, key=deg, reverse=True)
    caps = [list(E) for E in w]
    def rec(i):
        if i == len(z): return True
        D = z[i]
        tried = set()
        for j, cap in enumerate(caps):
            key = tuple(cap)
            if key in tried: continue
            if all(a <= b for a, b in zip(D, cap)):
                tried.add(key)
                for t in range(len(D)): cap[t] -= D[t]
                ok = rec(i + 1)
                for t in range(len(D)): cap[t] += D[t]
                if ok: return True
        return False
    return rec(0)

class Poset:
    def __init__(self, xbar):
        self.top = tuple(sorted(xbar))
        els = sorted(downset(self.top), key=lambda z: (rank(z), z))
        self.els = els
        self.idx = {z: i for i, z in enumerate(els)}
        n = len(els)
        self.down = [[] for _ in range(n)]
        self.up = [[] for _ in range(n)]
        for i, z in enumerate(els):
            for l in lower_covers(z):
                j = self.idx[l]   # must be inside (down-set)
                self.down[i].append(j)
                self.up[j].append(i)
        self.rk = [rank(z) for z in els]
    def __len__(self): return len(self.els)

# ---------------- isomorphism search (individualization-refinement) -------------

def _refine(P, Q, cp, cq):
    """joint colour refinement; returns (cp, cq) or None if histograms differ"""
    while True:
        sigs = {}
        def sig(X, c, i):
            return (c[i], tuple(sorted(c[j] for j in X.down[i])), tuple(sorted(c[j] for j in X.up[i])))
        sp = [sig(P, cp, i) for i in range(len(P))]
        sq = [sig(Q, cq, i) for i in range(len(Q))]
        allsig = sorted(set(sp) | set(sq))
        m = {s: t for t, s in enumerate(allsig)}
        ncp = [m[s] for s in sp]; ncq = [m[s] for s in sq]
        hp = {}; hq = {}
        for c in ncp: hp[c] = hp.get(c, 0) + 1
        for c in ncq: hq[c] = hq.get(c, 0) + 1
        if hp != hq: return None
        if len(hp) == len(set(cp)):
            return ncp, ncq
        cp, cq = ncp, ncq

def _initial(X):
    return [(X.rk[i], len(X.down[i]), len(X.up[i])) for i in range(len(X))]

def _norm(P, Q, ip, iq):
    allc = sorted(set(ip) | set(iq))
    m = {s: t for t, s in enumerate(allc)}
    return [m[s] for s in ip], [m[s] for s in iq]

def _check(P, Q, f):
    for i in range(len(P)):
        a = sorted(f[j] for j in P.down[i]); b = sorted(Q.down[f[i]])
        if a != b: return False
    return True

def find_iso(P, Q, fixed=(), want=None):
    """return one isomorphism (list f) extending the individualized pairs in fixed, or None.
    fixed: list of (i, j) pairs to individualize."""
    if len(P) != len(Q): return None
    cp, cq = _norm(P, Q, _initial(P), _initial(Q))
    for t, (i, j) in enumerate(fixed):
        if cp[i] != cq[j]: return None
    r = _refine(P, Q, cp, cq)
    if r is None: return None
    cp, cq = r
    for (i, j) in fixed:
        if cp[i] != cq[j]: return None
        nc = max(max(cp), max(cq)) + 1
        cp = cp[:]; cq = cq[:]
        cp[i] = nc; cq[j] = nc
        r = _refine(P, Q, cp, cq)
        if r is None: return None
        cp, cq = r
    return _search(P, Q, cp, cq)

def _search(P, Q, cp, cq):
    cells = {}
    for i, c in enumerate(cp): cells.setdefault(c, []).append(i)
    big = [(len(v), c) for c, v in cells.items() if len(v) > 1]
    if not big:
        inv = {c: j for j, c in enumerate(cq)}
        f = [inv[c] for c in cp]
        return f if _check(P, Q, f) else None
    _, c = min(big)
    v = cells[c][0]
    for u in [j for j, cc in enumerate(cq) if cc == c]:
        nc = max(max(cp), max(cq)) + 1
        ncp = cp[:]; ncq = cq[:]
        ncp[v] = nc; ncq[u] = nc
        r = _refine(P, Q, ncp, ncq)
        if r is None: continue
        f = _search(P, Q, r[0], r[1])
        if f is not None: return f
    return None

def aut_group(P):
    """stabilizer chain by orbit computation. returns (order, list of witness automorphisms).
    The witnesses (one per orbit point per level) generate Aut(P)."""
    order = 1
    gens = []
    fixed = []
    while True:
        cp, cq = _norm(P, P, _initial(P), _initial(P))
        r = _refine(P, P, cp, cq); cp = r[0]
        for (i, j) in fixed:
            nc = max(cp) + 1
            cp = cp[:]; cp[i] = nc
            r = _refine(P, P, cp, cp[:]); cp = r[0]
        cells = {}
        for i, c in enumerate(cp): cells.setdefault(c, []).append(i)
        big = [(len(v), c) for c, v in cells.items() if len(v) > 1]
        if not big: break
        _, c = min(big)
        v = cells[c][0]
        orb = 1
        for u in cells[c][1:]:
            f = find_iso(P, P, fixed=tuple(fixed) + ((v, u),))
            if f is not None:
                orb += 1
                gens.append(f)
        order *= orb
        fixed.append((v, v))
    return order, gens

def induced(P, Q, f):
    """is the isomorphism f: P -> Q induced by a bijection of monomials?"""
    psi = {}
    for i, z in enumerate(P.els):
        if len(z) == 1:
            w = Q.els[f[i]]
            if len(w) != 1: return False
            psi[z[0]] = w[0]
    for i, z in enumerate(P.els):
        img = tuple(sorted(psi[D] for D in z))
        if img != Q.els[f[i]]: return False
    return True

# ---------------- enumeration of non-unit multisets by content -------------

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def nonunit_multisets_of_content(lam):
    """all multisets of non-unit monomials whose sum is exactly the content lam
    (colours 0..k-1 with multiplicities lam)."""
    E = tuple(lam)
    res = set()
    divs = nonunit_divisors(E)
    def rec(start, rem, cur):
        if sum(rem) == 0:
            res.add(tuple(sorted(cur))); return
        for i in range(start, len(divs)):
            d = divs[i]
            if le(d, rem):
                cur.append(d); rec(i, sub(rem, d), cur); cur.pop()
    rec(0, E, [])
    return res

def canon(xbar):
    """canonical form of a multiset of monomials under permutations of colours
    (drops colours that do not occur)."""
    k = len(xbar[0])
    used = [c for c in range(k) if any(E[c] for E in xbar)]
    xs = [tuple(E[c] for c in used) for E in xbar]
    k = len(used)
    # colour invariant
    def cinv(c):
        return tuple(sorted((E[c], tuple(sorted(E))) for E in xs if E[c]))
    inv = [cinv(c) for c in range(k)]
    order = sorted(range(k), key=lambda c: inv[c])
    groups = []
    for c in order:
        if groups and inv[groups[-1][0]] == inv[c]: groups[-1].append(c)
        else: groups.append([c])
    best = None
    for perms in itertools.product(*[itertools.permutations(g) for g in groups]):
        perm = [c for g in perms for c in g]
        cand = tuple(sorted(tuple(E[c] for c in perm) for E in xs))
        if best is None or cand < best: best = cand
    return best

def shape(E): return tuple(sorted((e for e in E if e), reverse=True))

def connected(xbar):
    n = len(xbar)
    adj = [[j for j in range(n) if j != i and sum(min(a, b) for a, b in zip(xbar[i], xbar[j])) >= 2] for i in range(n)]
    seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in adj[i]:
            if j not in seen: seen.add(j); st.append(j)
    return len(seen) == n

def maximal_blocks(xbar):
    s = set(xbar)
    return [E for E in s if not any(F != E and le(E, F) for F in s)]
