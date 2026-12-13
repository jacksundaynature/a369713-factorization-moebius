"""Generic (number-agnostic) local computation around an element x of S_infinity (b = 3).

The same code runs on concrete integers and on symbolic linear expressions (class Lin, sym.py).
In symbolic mode every comparison is answered by an oracle that only reads the truncated pattern
of x; if the pattern does not decide a comparison, Undetermined is raised.  Hence a symbolic run that
finishes computes, for EVERY realization of the pattern, exactly what the concrete run computes
(each branch taken is valid for all realizations).  This is the program-proof of Lemma O.

Relative elements: (blocks, f), blocks = sorted tuple of (T, e), T = tuple of slot indices of x
merged into the block, e = extra reds.  Value of a block = sum_{i in T} r_i + e; blue = sum c_i.
Context ctx = (r, c, fx, s): slot values r (Num), slot blue counts c (int), flag of x, slack s (Num)
with a = sum r + 2 fx + s.
"""
import itertools, os
MUT = os.environ.get('MUT', '')

SHAPES = [(3,), (2, 1), (1, 1, 1)]

def val(ctx, T, e):
    r = ctx[0]
    v = e
    for i in T: v = r[i] + v
    return v

def blue(ctx, T):
    return sum(ctx[1][i] for i in T)

def blocks_vb(ctx, rel):
    return [(val(ctx, T, e), blue(ctx, T)) for T, e in rel[0]], rel[1]

def base_rel(ctx):
    return (tuple(sorted(((i,), 0) for i in range(len(ctx[0])))), ctx[2])

def weight_excess(ctx, vb, f):
    """(weight of element) - a  ; element is in S_a iff this is <= 0"""
    r, c, fx, s = ctx
    tot = 0
    for v, b in vb: tot = v + tot
    base = 0
    for x in r: base = x + base
    return (tot - base) + 2*(f - fx) - s

def in_S(ctx, vb, f):
    if weight_excess(ctx, vb, f) > 0: return False
    for v, b in vb:
        if b == 3 and v == 0: return False
    n11 = sum(1 for v, b in vb if b == 1 and v == 1)
    return n11 <= 1

def same(vb1, f1, vb2, f2):
    if f1 != f2 or len(vb1) != len(vb2): return False
    n = len(vb1)
    for p in itertools.permutations(range(n)):
        if all(vb1[i][1] == vb2[p[i]][1] for i in range(n)) and all(vb1[i][0] == vb2[p[i]][0] for i in range(n)):
            return True
    return False

def moves(ctx, rel):
    """covers of rel inside S_a: list of (descriptor, rel', vb', f'), deduplicated by concrete value"""
    blocks, f = rel
    out = []
    n = len(blocks)
    for b in range(n):
        T, e = blocks[b]
        nb = list(blocks); nb[b] = (T, e + 1)
        out.append((('R', b), (tuple(sorted(nb)), f)))
        if f == 1:
            nb = list(blocks); nb[b] = (T, e + 2)
            out.append((('A', b), (tuple(sorted(nb)), 0)))
    if f == 0:
        out.append((('F',), (blocks, 1)))
    for b, b2 in itertools.combinations(range(n), 2):
        (T, e), (T2, e2) = blocks[b], blocks[b2]
        nb = [blocks[t] for t in range(n) if t not in (b, b2)] + [(tuple(sorted(T + T2)), e + e2)]
        out.append((('M', b, b2), (tuple(sorted(nb)), f)))
    res = []
    for d, r in out:
        vb, f2 = blocks_vb(ctx, r)
        if not in_S(ctx, vb, f2): continue
        if any(same(vb, f2, vb3, f3) for d3, r3, vb3, f3 in res): continue
        res.append((d, r, vb, f2))
    return res

_LEQ = {}
_SURJ = {}

def _k(v):
    return (v.c, v.k0) if hasattr(v, 'k0') else v

def leq(vbx, fx, vby, fy):
    """mirror of smodel.leq on (value, blue) block lists (memoized per signature run)"""
    key = (tuple((_k(v), b) for v, b in vbx), fx, tuple((_k(v), b) for v, b in vby), fy)
    if key in _LEQ: return _LEQ[key]
    res = _leq(vbx, fx, vby, fy)
    _LEQ[key] = res
    return res

def _leq(vbx, fx, vby, fy):
    nx, ny = len(vbx), len(vby)
    if ny > nx: return False
    if (nx, ny) not in _SURJ:
        _SURJ[(nx, ny)] = [sg for sg in itertools.product(range(ny), repeat=nx) if len(set(sg)) == ny]
    for sgm in _SURJ[(nx, ny)]:
        bl = [0]*ny
        for i, j in enumerate(sgm): bl[j] += vbx[i][1]
        if any(bl[j] != vby[j][1] for j in range(ny)): continue
        rd = [0]*ny
        for i, j in enumerate(sgm): rd[j] = vbx[i][0] + rd[j]
        if any(rd[j] > vby[j][0] for j in range(ny)): continue
        if fx == 1 and fy == 0 and MUT != 'leq_noflag':
            if not any(vby[j][0] - rd[j] >= 2 for j in range(ny)): continue
        return True
    return False

def surjections(blues_src, blues_tgt):
    n, m = len(blues_src), len(blues_tgt)
    for s in itertools.product(range(m), repeat=n):
        if len(set(s)) != m: continue
        tot = [0]*m
        for i, j in enumerate(s): tot[j] += blues_src[i]
        if tot == list(blues_tgt): yield s

def vmax(p, q):
    return p if p >= q else q

def minimal_valid(l, shape):
    """minimal value vectors >= l whose element satisfies the support conditions; returns bump vectors"""
    k = len(shape)
    if shape == (3,):
        return [[1 if l[0] == 0 else 0]]
    if shape == (2, 1):
        return [[0, 0]]
    ones = [i for i in range(3) if l[i] == 1]
    if len(ones) <= 1: return [[0, 0, 0]]
    out = []
    for keep in ones:
        out.append([1 if (i in ones and i != keep) else 0 for i in range(3)])
    return out

def candidates(ctx, urel, vrel):
    """Lemma U candidates: dict key -> (vb, f).  Keys are combinatorial."""
    (Bu, fu), (Bv, fv) = urel, vrel
    vbu, _ = blocks_vb(ctx, urel); vbv, _ = blocks_vb(ctx, vrel)
    res = {}
    for shape in SHAPES:
        if len(shape) > min(len(Bu), len(Bv)): continue
        for su in surjections([b for v, b in vbu], shape):
            for sv in surjections([b for v, b in vbv], shape):
                for fy in (0, 1):
                    optu = [None] if fu == 0 else (['flag'] if fy == 1 else []) + ([] if MUT == 'cand_noabsorb' else list(range(len(shape))))
                    optv = [None] if fv == 0 else (['flag'] if fy == 1 else []) + list(range(len(shape)))
                    for cu in optu:
                        for cv in optv:
                            lu = [0]*len(shape); lv = [0]*len(shape)
                            for i, j in enumerate(su): lu[j] = vbu[i][0] + lu[j]
                            for i, j in enumerate(sv): lv[j] = vbv[i][0] + lv[j]
                            if isinstance(cu, int): lu[cu] = lu[cu] + 2
                            if isinstance(cv, int): lv[cv] = lv[cv] + 2
                            l = [vmax(p, q) for p, q in zip(lu, lv)]
                            for bump in minimal_valid(l, shape):
                                vb = [(l[t] + bump[t], shape[t]) for t in range(len(shape))]
                                if in_S(ctx, vb, fy):
                                    res[(shape, su, sv, fy, cu, cv, tuple(bump))] = (vb, fy)
    return res

def signature(ctx):
    """everything the RAO conditions at x depend on, in combinatorial terms"""
    _LEQ.clear()
    r, c, fx, s = ctx
    if (s + fx + len(r) - 1) <= 2:
        return ('near_top',)
    atoms = moves(ctx, base_rel(ctx))
    covs = [moves(ctx, r) for d, r, vb, f in atoms]
    p1 = tuple(d for d, r, vb, f in atoms)
    p2 = tuple(tuple(d2 for d2, r2, vb2, f2 in cv) for cv in covs)
    # p3[k][j][t]: atom k <= t-th cover of atom j
    p3 = tuple(tuple(tuple(leq(vbk, fk, vb2, f2) for d2, r2, vb2, f2 in covs[j]) for j in range(len(atoms)))
               for dk, rk_, vbk, fk in atoms)
    p4 = []
    for i in range(len(atoms)):
        for j in range(len(atoms)):
            if i == j: continue
            cand = candidates(ctx, atoms[i][1], atoms[j][1])
            # axiom (ii) for the pair only needs, per candidate, the set of covers of a_j below it;
            # keep the distinct such sets (as 0/1 tuples), sorted
            p4.append(tuple(sorted(set(tuple(leq(vb2, f2, vb, fy) for d2, r2, vb2, f2 in covs[j])
                                       for k, (vb, fy) in cand.items()))))
    # rank(top) - rank(x) = s + fx + (#slots) - 1 ; intervals of length <= 2 need no ordering
    return (p1, p2, p3, tuple(p4))

def ctx_of(x, a):
    """concrete context of an element x of S_a (smodel encoding)"""
    B, f = x
    if len(B) == 3: S = sorted(B)
    elif len(B) == 2: S = [b for b in B if b[1] == 2] + [b for b in B if b[1] == 1]
    else: S = list(B)
    s = a - sum(r for r, c in B) - 2*f
    return ([r for r, c in S], [c for r, c in S], f, s)

def to_smodel(vb, f):
    return (tuple(sorted(vb)), f)
