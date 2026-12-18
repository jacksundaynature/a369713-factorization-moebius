"""Independent referee check for ANS-279 (standard library only).
Everything is recomputed from the definitions of paper6.md Section 1, 2, 5."""
import itertools, sys
from collections import Counter

def ms(x): return tuple(sorted(x))
def msub(a, b):  # multiset a subset of b
    ca, cb = Counter(a), Counter(b)
    return all(cb[k] >= v for k, v in ca.items())
def mminus(a, b):
    c = Counter(a); c.subtract(Counter(b))
    assert all(v >= 0 for v in c.values())
    return ms(c.elements())

def partitions_into(W, y):
    """all realizations: partitions of multiset W into classes with sums = multiset y"""
    W = sorted(W, reverse=True); y = sorted(y)
    res = set()
    def rec(i, bins, rem):
        if i == len(W):
            if all(r == 0 for r in rem):
                res.add(ms(ms(b) for b in bins))
            return
        seen = set()
        for j in range(len(bins)):
            key = (rem[j], ms(bins[j]))
            if key in seen or rem[j] < W[i]: continue
            seen.add(key)
            bins[j].append(W[i]); rem[j] -= W[i]
            rec(i + 1, bins, rem)
            bins[j].pop(); rem[j] += W[i]
    rec(0, [[] for _ in y], list(y))
    return sorted(res)

def set_partitions(n):
    if n == 0: yield []; return
    for p in set_partitions(n - 1):
        for i in range(len(p)):
            yield p[:i] + [p[i] + [n - 1]] + p[i + 1:]
        yield p + [[n - 1]]

def fams_into_class(E):
    """families (multisets of groups, |g|>=2) packing into the single class E"""
    out = set()
    for p in set_partitions(len(E)):
        out.add(ms(ms(E[i] for i in b) for b in p if len(b) >= 2))
    return out

def subgroups(E):
    out = set()
    for r in range(2, len(E) + 1):
        for c in itertools.combinations(E, r): out.add(ms(c))
    return out

class Pair:
    def __init__(s, W, y):
        s.W = ms(W); s.y = ms(y)
        s.R = partitions_into(s.W, s.y)
        s.Rbig = [ms(c for c in R if len(c) >= 2) for R in s.R]
        s.M = set()
        for R in s.R:
            for c in R: s.M |= subgroups(c)
        s.D = set()
        for R in s.R:
            lists = [sorted(fams_into_class(c)) for c in R]
            for combo in itertools.product(*lists):
                s.D.add(ms(g for f in combo for g in f))
    def ev(s, z):
        C = [v for g in z for v in g]
        return ms(list(mminus(s.W, C)) + [sum(g) for g in z])
    def sumfree(s): return all(sum(g) not in s.W for g in s.M)
    def reduced(s):
        return all(any(len(c) >= 2 and sum(c) == t for R in s.R for c in R) for t in set(s.y))
    def fibres(s):
        F = {}
        for z in s.D: F.setdefault(s.ev(z), []).append(z)
        return F

def can_reach(Z, y, memo):
    k = (Z, y)
    if k not in memo: memo[k] = len(partitions_into(Z, y)) > 0
    return memo[k]

def interval(W, y):
    """the interval computed directly from the merge definition (independent of D)"""
    W = ms(W); y = ms(y); memo = {}
    elems = {W}; frontier = [W]; covers = set()
    while frontier:
        nf = []
        for Z in frontier:
            for i, j in itertools.combinations(range(len(Z)), 2):
                Z2 = ms([Z[k] for k in range(len(Z)) if k not in (i, j)] + [Z[i] + Z[j]])
                if not can_reach(Z2, y, memo): continue
                covers.add((Z, Z2))
                if Z2 not in elems: elems.add(Z2); nf.append(Z2)
        frontier = nf
    return elems, covers

class Poset:
    def __init__(s, elems, covers):
        s.E = list(elems); idx = {e: i for i, e in enumerate(s.E)}; s.n = len(s.E)
        s.up = [set() for _ in s.E]; s.dn = [set() for _ in s.E]
        for a, b in covers: s.up[idx[a]].add(idx[b]); s.dn[idx[b]].add(idx[a])
        bots = [i for i in range(s.n) if not s.dn[i]]
        assert len(bots) == 1
        s.rk = [None] * s.n; s.rk[bots[0]] = 0; q = [bots[0]]
        while q:
            i = q.pop()
            for j in s.up[i]:
                if s.rk[j] is None: s.rk[j] = s.rk[i] + 1; q.append(j)
                assert s.rk[j] == s.rk[i] + 1
        s.below = [s._closure(i, s.dn) for i in range(s.n)]
        s.above = [s._closure(i, s.up) for i in range(s.n)]
    def _closure(s, i, adj):
        seen = {i}; st = [i]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b not in seen: seen.add(b); st.append(b)
        return seen
    def ranknums(s):
        c = Counter(s.rk); return tuple(c[r] for r in range(max(s.rk) + 1))
    def inv(s, i):
        return (s.rk[i], len(s.up[i]), len(s.dn[i]), len(s.below[i]), len(s.above[i]),
                ms(len(s.dn[j]) for j in s.up[i]), ms(len(s.up[j]) for j in s.dn[i]))
    def proper_components(s):
        top = max(range(s.n), key=lambda i: s.rk[i]); bot = s.rk.index(0)
        P = [i for i in range(s.n) if i not in (top, bot)]
        Ps = set(P); comp = 0; seen = set()
        for i in P:
            if i in seen: continue
            comp += 1; st = [i]; seen.add(i)
            while st:
                a = st.pop()
                for b in (s.below[a] | s.above[a]) & Ps:
                    if b not in seen: seen.add(b); st.append(b)
        return comp

def isomorphic(A, B):
    if A.n != B.n or A.ranknums() != B.ranknums(): return False
    ia = [A.inv(i) for i in range(A.n)]; ib = [B.inv(i) for i in range(B.n)]
    if Counter(ia) != Counter(ib): return False
    order = sorted(range(A.n), key=lambda i: (A.rk[i], i))
    cand = {i: [j for j in range(B.n) if ib[j] == ia[i]] for i in range(A.n)}
    f = {}; used = set()
    def ok(i, j):
        for a, b in f.items():
            if (a in A.up[i]) != (b in B.up[j]): return False
            if (a in A.dn[i]) != (b in B.dn[j]): return False
        return True
    def rec(k):
        if k == len(order): return True
        i = order[k]
        for j in cand[i]:
            if j in used or not ok(i, j): continue
            f[i] = j; used.add(j)
            if rec(k + 1): return True
            del f[i]; used.discard(j)
        return False
    return rec(0)

def product(P, Q):
    E = [(a, b) for a in range(P.n) for b in range(Q.n)]
    cov = [((a, b), (a2, b)) for a in range(P.n) for a2 in P.up[a] for b in range(Q.n)]
    cov += [((a, b), (a, b2)) for a in range(P.n) for b in range(Q.n) for b2 in Q.up[b]]
    return Poset(E, cov)

def chain(n): return Poset(list(range(n)), [(i, i + 1) for i in range(n - 1)])
def boolean(n):
    E = list(range(2 ** n))
    return Poset(E, [(s, s | (1 << k)) for s in E for k in range(n) if not s >> k & 1])
def H(S, T):
    def tag(P, t, i):
        if P.rk[i] == 0: return 'bot'
        if P.rk[i] == max(P.rk): return 'top'
        return (t, i)
    cov = set()
    for P, t in ((S, 'S'), (T, 'T')):
        for i in range(P.n):
            for j in P.up[i]: cov.add((tag(P, t, i), tag(P, t, j)))
    E = {x for c in cov for x in c}
    return Poset(E, cov)

# ---------- local gluing search (Definition 1.2) ----------
def local_gluings(P, Q, limit=10):
    if len(P.M) != len(Q.M): return []
    MP = sorted(P.M, key=lambda g: (len(g), g)); MQ = sorted(Q.M, key=lambda g: (len(g), g))
    incP = {(a, b) for a in MP for b in MP if msub(a, b)}
    incQ = {(a, b) for a in MQ for b in MQ if msub(a, b)}
    famP = {T: fams_into_class(T) for T in MP}; famQ = {T: fams_into_class(T) for T in MQ}
    found = []; f = {}; used = set()
    def check_full():
        # (a): families packing into T  <->  images packing into f(T)
        for T in MP:
            img = {ms(f[g] for g in z) for z in famP[T]}
            if img != famQ[f[T]]: return False
        # (b)
        rp = {ms(f[g] for g in R) for R in P.Rbig}
        if rp != set(Q.Rbig) or len(P.Rbig) != len(Q.Rbig): return False
        # (c): D maps onto D' and the equivalence ~ is preserved
        img = {z: ms(f[g] for g in z) for z in P.D}
        if set(img.values()) != Q.D: return False
        clsP = {};
        for z in P.D: clsP.setdefault(P.ev(z), set()).add(img[z])
        clsQ = {}
        for z in Q.D: clsQ.setdefault(Q.ev(z), set()).add(z)
        return sorted(map(sorted, clsP.values())) == sorted(map(sorted, clsQ.values()))
    def rec(k):
        if len(found) >= limit: return
        if k == len(MP):
            if check_full(): found.append(dict(f))
            return
        a = MP[k]
        for b in MQ:
            if b in used or len(b) != len(a): continue
            if any(((x, a) in incP) != ((f[x], b) in incQ) or ((a, x) in incP) != ((b, f[x]) in incQ) for x in f):
                continue
            f[a] = b; used.add(b); rec(k + 1); del f[a]; used.discard(b)
    rec(0)
    return found

def count_size_incl_bijections(P, Q):
    """number of bijections M->M' preserving sizes and inclusion (necessary for (a) with r=1)"""
    MP = sorted(P.M, key=lambda g: (len(g), g)); MQ = sorted(Q.M, key=lambda g: (len(g), g))
    if len(MP) != len(MQ): return 0
    cnt = 0; f = {}; used = set()
    def rec(k):
        nonlocal cnt
        if k == len(MP): cnt += 1; return
        a = MP[k]
        for b in MQ:
            if b in used or len(b) != len(a): continue
            if any(msub(x, a) != msub(f[x], b) or msub(a, x) != msub(b, f[x]) for x in f): continue
            f[a] = b; used.add(b); rec(k + 1); del f[a]; used.discard(b)
    rec(0); return cnt

def report(name, W, y):
    P = Pair(W, y)
    E, cov = interval(W, y)
    pos = Poset(E, cov)
    F = P.fibres()
    assert set(F) == set(E), "Lemma 1.1 bijection check failed"
    top = P.y
    nontriv = {Z: len(F[Z]) for Z in F if len(F[Z]) > 1}
    print(f"{name}: W={P.W} y={P.y}")
    print(f"  realizations ({len(P.R)}): {P.Rbig}")
    common = set.intersection(*[set(R) for R in P.Rbig])
    print(f"  common classes: {common}  sumfree={P.sumfree()} reduced={P.reduced()}")
    print(f"  |M|={len(P.M)} |D|={len(P.D)} |[W,y]|={pos.n} ranks={pos.ranknums()}")
    print(f"  nontrivial fibres: {[(Z == top, n) for Z, n in nontriv.items()]}")
    print(f"  proper-part components: {pos.proper_components()}")
    trip = [g for g in P.M if len(g) == 3]
    print(f"  triples in M and #pairs below: {[(g, sum(1 for h in P.M if len(h)==2 and msub(h,g))) for g in trip]}")
    return P, pos

if __name__ == "__main__":
    ex = {
        'A9': ((1,1,3,3,4,7,7,9,9), (6,10,10,18)),
        'A10': ((1,3,3,5,7,7,9,9,13,13), (6,14,16,16,18)),
        'B9a': ((1,1,3,3,4,7,8,8,10), (6,11,11,17)),
        'B9b': ((2,3,4,4,6,6,6,7,7), (8,9,10,18)),
        'B10': ((1,3,3,5,5,7,7,9,9,11), (6,8,14,14,18)),
        'C9': ((1,2,3,3,5,7,7,8,8), (6,9,10,19)),
        'C10': ((1,3,3,5,5,7,7,9,9,11), (6,8,12,16,18)),
    }
    X = product(chain(3), boolean(3)); Y = boolean(5)
    Hs = {'A': H(X, X), 'B': H(X, Y), 'C': H(Y, Y)}
    for k, h in Hs.items(): print(f"H_{k}: n={h.n} ranks={h.ranknums()}")
    res = {}
    for name, (W, y) in ex.items():
        res[name] = report(name, W, y)
        cl = name[0]
        print(f"  isomorphic to H_{cl}: {isomorphic(res[name][1], Hs[cl])}")
        for c2, h in Hs.items():
            if c2 != cl and h.n == res[name][1].n:
                print(f"  isomorphic to H_{c2}: {isomorphic(res[name][1], h)}")
    print("pairwise isomorphism / size+inclusion bijections / local gluings:")
    names = list(ex)
    for a, b in itertools.combinations(names, 2):
        iso = isomorphic(res[a][1], res[b][1])
        if a[0] == b[0] or iso:
            nb = count_size_incl_bijections(res[a][0], res[b][0])
            lg = local_gluings(res[a][0], res[b][0])
            print(f"  {a}-{b}: iso={iso} |M|={len(res[a][0].M)},{len(res[b][0].M)} incl-bij={nb} local gluings={len(lg)}")
    # positive control: B9a against itself scaled by 2 and against an order-changing relabelling
    for name in names:
        P = res[name][0]
        Q2 = Pair(tuple(2 * v for v in P.W), tuple(2 * v for v in P.y))
        print(f"  control {name} vs 2*{name}: local gluings found={len(local_gluings(P, Q2))} (automorphisms incl.)")
