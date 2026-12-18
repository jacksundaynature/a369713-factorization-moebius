#!/usr/bin/env python3
"""Referee REF278: independent rank-four census of reduced sum-free intervals [W,y]
with integer values, written from the definitions of paper6 Sections 1-2 only.
Does not import or run anything from the author's folder.

Usage: python3 r4.py census LO HI [nmin nmax]   values LO..HI, |W| in nmin..nmax (default 5..8)
       python3 r4.py examples
"""
import sys, itertools, time, resource
from collections import Counter, defaultdict

# ---------- basic combinatorics ----------
def set_partitions(idx):
    if not idx:
        yield []
        return
    first, rest = idx[0], idx[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i+1:]
        yield [[first]] + p

PARTS = {}      # n -> list of index partitions with all classes >= 2 and exactly n-4 classes
ALLPARTS = {}   # m -> all set partitions of range(m)
def parts(n):
    if n not in PARTS:
        PARTS[n] = [p for p in set_partitions(list(range(n)))
                    if len(p) == n - 4 and all(len(c) >= 2 for c in p)]
    return PARTS[n]
def allparts(m):
    if m not in ALLPARTS:
        ALLPARTS[m] = list(set_partitions(list(range(m))))
    return ALLPARTS[m]

def msub(a, b):
    """multiset a - b (b must be contained in a)"""
    c = Counter(a); c.subtract(b)
    assert min(c.values(), default=0) >= 0
    return tuple(sorted(c.elements()))
def contained(g, T):
    a, b = Counter(g), Counter(T)
    return all(b[k] >= v for k, v in a.items())

def subfamilies(C):
    """all families packing into the single multiset C: partial partitions, singletons dropped"""
    out = set()
    for p in allparts(len(C)):
        out.add(tuple(sorted(tuple(sorted(C[i] for i in b)) for b in p if len(b) >= 2)))
    return out

# ---------- interval data ----------
class Interval:
    def __init__(self, W, y, reals):
        self.W = tuple(sorted(W)); self.y = tuple(sorted(y)); self.reals = reals
        self.n = len(W)
        M = set()
        for R in reals:
            for C in R:
                for k in range(2, len(C) + 1):
                    for g in itertools.combinations(C, k):
                        M.add(g)
        self.M = sorted(M)
        fams = set()
        for R in reals:
            per = [subfamilies(C) for C in R]
            for combo in itertools.product(*per):
                fams.add(tuple(sorted(g for f in combo for g in f)))
        self.D = sorted(fams)
        self.ev = {}
        for f in self.D:
            cont = [v for g in f for v in g]
            self.ev[f] = tuple(sorted(msub(self.W, cont) + tuple(sum(g) for g in f)))
        elems = sorted(set(self.ev.values()), key=lambda Z: (-len(Z), Z))
        self.elems = elems
        ix = {Z: i for i, Z in enumerate(elems)}
        self.ix = ix
        up = [set() for _ in elems]
        for Z in elems:
            L = list(Z)
            for i in range(len(L)):
                for j in range(i + 1, len(L)):
                    Zp = tuple(sorted(L[:i] + L[i+1:j] + L[j+1:] + [L[i] + L[j]]))
                    if Zp in ix: up[ix[Z]].add(ix[Zp])
        down = [set() for _ in elems]
        for a in range(len(elems)):
            for b in up[a]: down[b].add(a)
        self.up = up; self.down = down
        self.rank = [self.n - len(Z) for Z in elems]
        self.injective = len(self.D) == len(elems)
        self.profile = tuple(Counter(self.rank)[r] for r in range(max(self.rank) + 1))
        fib = defaultdict(list)
        for f in self.D: fib[self.ev[f]].append(f)
        self.fib = fib

def analyse(W, y, plist):
    """W sorted tuple of positive ints, y sorted tuple, plist = index partitions giving y.
    Returns Interval if (W,y) is reduced and sum-free of rank 4, else None."""
    Ws = set(W)
    if Ws & set(y): return None          # reduced + sum-free => no entry of y lies in W
    reals = set()
    for p in plist:
        reals.add(tuple(sorted(tuple(W[i] for i in c) for c in p)))
    for R in reals:
        for C in R:
            for k in range(2, len(C) + 1):
                for g in itertools.combinations(C, k):
                    if sum(g) in Ws: return None
    return Interval(W, y, sorted(reals))

def interval_of(W, y):
    W = tuple(sorted(W)); y = tuple(sorted(y)); n = len(W)
    assert n - len(y) == 4
    pl = [p for p in parts(n) if tuple(sorted(sum(W[i] for i in c) for c in p)) == y]
    return analyse(W, y, pl)

# ---------- isomorphism of posets (cover graphs) ----------
def wl(P, rounds=4):
    col = [hash((P.rank[i], len(P.down[i]), len(P.up[i]))) for i in range(len(P.elems))]
    for _ in range(rounds):
        col = [hash((col[i], tuple(sorted(col[j] for j in P.down[i])),
                     tuple(sorted(col[j] for j in P.up[i])))) for i in range(len(col))]
    return col
def invariant(P):
    if not hasattr(P, '_wl'): P._wl = wl(P)
    return (P.profile, tuple(sorted(Counter(P._wl).items())))

def isomorphic(P, Q):
    n = len(P.elems)
    if n != len(Q.elems) or invariant(P) != invariant(Q): return False
    cp, cq = P._wl, Q._wl
    order = sorted(range(n), key=lambda i: (P.rank[i], -len(P.down[i])))
    byc = defaultdict(list)
    for j in range(n): byc[cq[j]].append(j)
    m = {}; used = set()
    def ok(i, j):
        for a in P.down[i]:
            if a in m and m[a] not in Q.down[j]: return False
        for a in P.up[i]:
            if a in m and m[a] not in Q.up[j]: return False
        return True
    def bt(k):
        if k == n:
            for i in range(n):
                if {m[a] for a in P.down[i]} != Q.down[m[i]]: return False
            return True
        i = order[k]
        for j in byc[cp[i]]:
            if j in used or not ok(i, j): continue
            m[i] = j; used.add(j)
            if bt(k + 1): return True
            del m[i]; used.discard(j)
        return False
    return bt(0)

# ---------- local gluing search, Definition 1.2 (a)(b)(c) checked directly ----------
def gfeatures(P):
    feats = {}
    famcount = Counter(g for f in P.D for g in set(f))
    for g in P.M:
        sub = sum(1 for h in P.M if h != g and contained(h, g))
        sup = sum(1 for h in P.M if h != g and contained(g, h))
        inc = tuple(sorted(Counter(R)[g] for R in P.reals if g in R))
        feats[g] = (len(g), sub, sup, inc, famcount[g])
    return feats

def find_gluing(P, Q):
    if len(P.M) != len(Q.M) or len(P.D) != len(Q.D) or len(P.reals) != len(Q.reals): return None
    fP, fQ = gfeatures(P), gfeatures(Q)
    if sorted(fP.values()) != sorted(fQ.values()): return None
    # order: groups in decreasing size, those occurring as realization classes first
    order = sorted(P.M, key=lambda g: (-len(g), -len(fP[g][3]), g))
    pos = {g: i for i, g in enumerate(order)}
    cand = {g: [h for h in Q.M if fQ[h] == fP[g]] for g in order}
    incP = {(g, h): contained(g, h) for g in P.M for h in P.M}
    incQ = {(g, h): contained(g, h) for g in Q.M for h in Q.M}
    Rset = set(Q.reals)
    # realizations / families checked when their last group is assigned
    real_at = defaultdict(list)
    for R in P.reals: real_at[max(pos[g] for g in R)].append(R)
    fam_at = defaultdict(list)
    for f in P.D:
        if f: fam_at[max(pos[g] for g in f)].append(f)
    Dq = set(Q.D)
    fibid_P = {f: P.ev[f] for f in P.D}; fibsz_P = {Z: len(v) for Z, v in P.fib.items()}
    fibsz_Q = {Z: len(v) for Z, v in Q.fib.items()}
    psi = {}; used = set(); fmap = {}; fmap_inv = {}
    def img(f): return tuple(sorted(psi[g] for g in f))
    def bt(k):
        if k == len(order): return True
        g = order[k]
        for h in cand[g]:
            if h in used: continue
            good = True
            for g2, h2 in psi.items():
                if incP[(g, g2)] != incQ[(h, h2)] or incP[(g2, g)] != incQ[(h2, h)]:
                    good = False; break
            if not good: continue
            psi[g] = h; used.add(h)
            added = []
            for R in real_at[k]:
                if img(R) not in Rset: good = False; break
            if good:
                for f in fam_at[k]:
                    fi = img(f)
                    if fi not in Dq: good = False; break
                    a, b = fibid_P[f], Q.ev[fi]
                    if fibsz_P[a] != fibsz_Q[b]: good = False; break
                    if a in fmap:
                        if fmap[a] != b: good = False; break
                    elif b in fmap_inv:
                        good = False; break
                    else:
                        fmap[a] = b; fmap_inv[b] = a; added.append(a)
            if good and bt(k + 1): return True
            for a in added: del fmap_inv[fmap[a]]; del fmap[a]
            del psi[g]; used.discard(h)
        return False
    if not bt(0): return None
    # final direct verification of Definition 1.2
    # (a) for every T in M: families packing into T <-> families packing into psi(T)
    for T in P.M:
        if {img(f) for f in subfamilies(T) if f} != {f for f in subfamilies(psi[T]) if f}: return 'FAIL-a'
    # (b)
    if {img(R) for R in P.reals} != set(Q.reals): return 'FAIL-b'
    # D bijection and (c): A ~ B iff psi(A) ~ psi(B), with the cancelled form of Definition 1.2(c)
    if {img(f) for f in P.D} != set(Q.D): return 'FAIL-D'
    def key(f):   # {sigma(A_i)} + C(B) = {sigma(B_j)} + C(A)  <=>  same content and same sums
        return (tuple(sorted(v for g in f for v in g)), tuple(sorted(sum(g) for g in f)))
    cls = defaultdict(set)
    for f in P.D: cls[key(f)].add(f)
    clsQ = defaultdict(set)
    for f in Q.D: clsQ[key(f)].add(f)
    for f in P.D:
        if {img(x) for x in cls[key(f)]} != clsQ[key(img(f))]: return 'FAIL-c'
    return dict(psi)

# ---------- census ----------
def census(lo, hi, nmin=5, nmax=8):
    t0 = time.time()
    classes = []                 # dict(P, rep, inj, nset, glue_reps, count)
    buckets = defaultdict(list)
    stats = Counter()
    lemma1_bad = 0; vi_mix = 0
    for n in range(nmin, nmax + 1):
        pl = parts(n)
        for W in itertools.combinations_with_replacement(range(lo, hi + 1), n):
            byy = defaultdict(list)
            for p in pl:
                byy[tuple(sorted(sum(W[i] for i in c) for c in p))].append(p)
            for y, plist in byy.items():
                P = analyse(W, y, plist)
                if P is None: continue
                stats['valid', n] += 1
                if not P.injective: stats['noninj', n] += 1
                if len(P.reals) > 1: stats['multireal', n] += 1
                # Lemma 1 (3),(4): fibre sizes by rank
                for Z, fs in P.fib.items():
                    r = n - len(Z)
                    if (r <= 2 and len(fs) != 1) or (r == 3 and len(fs) > 2): lemma1_bad += 1
                inv = invariant(P)
                found = None
                for c in buckets[inv]:
                    stats['iso_tests'] += 1
                    if isomorphic(P, c['P']): found = c; break
                if found is None:
                    found = dict(P=P, rep=(W, y), inj={P.injective}, nset={n}, glue_reps=[], count=0,
                                 rhos={len(P.reals)})
                    classes.append(found); buckets[inv].append(found)
                found['count'] += 1; found['inj'].add(P.injective); found['nset'].add(n)
                found['rhos'].add(len(P.reals))
                if not P.injective:
                    hit = False
                    for R in found['glue_reps']:
                        stats['glue_tests'] += 1
                        res = find_gluing(P, R)
                        if isinstance(res, str): stats['glue_verify_fail'] += 1
                        if isinstance(res, dict): hit = True; stats['glue_found'] += 1; break
                    if not hit:
                        found['glue_reps'].append(P)
        print('done n=%d elapsed %.1f s' % (n, time.time() - t0), flush=True)
    for c in classes:
        if len(c['inj']) > 1: vi_mix += 1
    nonvi = [c for c in classes if False in c['inj']]
    print('RANGE values %d..%d, |W| %d..%d' % (lo, hi, nmin, nmax))
    for n in range(nmin, nmax + 1):
        print('n=%d valid %d noninjective %d multiple-realizations %d classes-encountered %d noninjective-classes %d' % (
            n, stats['valid', n], stats['noninj', n], stats['multireal', n],
            sum(1 for c in classes if n in c['nset']),
            sum(1 for c in nonvi if n in c['nset'])))
    print('TOTAL valid', sum(stats['valid', n] for n in range(nmin, nmax + 1)),
          'classes', len(classes), 'noninjective classes', len(nonvi),
          'value-injective classes', len(classes) - len(nonvi))
    print('classes mixing VI and non-VI:', vi_mix)
    print('noninjective classes whose |W| is not constant:', sum(1 for c in nonvi if len(c['nset']) > 1))
    print('Lemma 1 fibre-size violations:', lemma1_bad)
    print('iso tests', stats['iso_tests'], 'gluing tests', stats['glue_tests'], 'gluings found and verified', stats['glue_found'],
          'verification failures', stats['glue_verify_fail'])
    comps = Counter(len(c['glue_reps']) for c in nonvi)
    print('noninjective classes by number of local-gluing components:', dict(comps))
    for c in nonvi:
        if len(c['glue_reps']) > 1:
            print('SPLIT CLASS rep', c['rep'], 'components', [(R.W, R.y) for R in c['glue_reps']])
    print('realization-count distribution over classes:', dict(Counter(max(c['rhos']) for c in classes)))
    print('elapsed %.1f s maxrss %d' % (time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    return classes

def examples():
    for W, y in [((11, 12, 12, 13, 30), (78,)), ((11, 12, 12, 14, 30), (79,)),
                 ((1, 4, 6, 11, 13, 16), (17, 34))]:
        P = interval_of(W, y)
        print('W', W, 'y', y, 'valid', P is not None)
        if P is None: continue
        print('  realizations', len(P.reals), P.reals)
        print('  |D|', len(P.D), 'rank numbers', P.profile, 'value-injective', P.injective)
        nt = [fs for Z, fs in P.fib.items() if len(fs) > 1 and Z != P.y]
        print('  nontrivial proper fibres', nt)

if __name__ == '__main__':
    if sys.argv[1] == 'census':
        a = list(map(int, sys.argv[2:]))
        census(*a)
    else:
        examples()
