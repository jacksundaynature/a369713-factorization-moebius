"""Local machinery around an element x of S_infinity (b = 3), in coordinates RELATIVE to x.

x has 'slots' (its blue blocks, in canonical order) with concrete values r_i and blue counts c_i.
A relative element above x is (blocks, f) with blocks a sorted tuple of (T, e): T = sorted tuple of
slot indices (the slots of x merged into this block), e = extra reds added; its concrete value is
sum_{i in T} r_i + e and its blue count sum_{i in T} c_i.  All order relations are decided on the
concrete elements with smodel.leq (the ground-truth order).
"""
import itertools
import smodel

def slots_of(x):
    """canonical slot list of x: D sorted by red count; J = [pair block, lone block]; U = [block]."""
    B, f = x
    if len(B) == 3: return sorted(B)
    if len(B) == 2: return [b for b in B if b[1] == 2] + [b for b in B if b[1] == 1]
    return list(B)

def base_rel(x):
    S = slots_of(x)
    return (tuple(sorted(((i,), 0) for i in range(len(S)))), x[1])

def concretize(rel, S):
    blocks, f = rel
    B = tuple(sorted((sum(S[i][0] for i in T) + e, sum(S[i][1] for i in T)) for T, e in blocks))
    return (B, f)

def in_S(el, a):
    B, f = el
    if sum(r for r, c in B) + 2*f > a: return False
    if any(r == 0 and c == 3 for r, c in B): return False
    if sum(1 for r, c in B if (r, c) == (1, 1)) > 1: return False
    return True

def moves(rel, S, a):
    """all covers of rel inside S_a, as (descriptor, rel', concrete) with duplicates (same concrete) removed;
    descriptor indices refer to positions in rel's sorted block tuple."""
    blocks, f = rel
    out = []
    n = len(blocks)
    for b in range(n):
        T, e = blocks[b]
        nb = list(blocks); nb[b] = (T, e+1)
        out.append((('R', b), (tuple(sorted(nb)), f)))
        if f == 1:
            nb = list(blocks); nb[b] = (T, e+2)
            out.append((('A', b), (tuple(sorted(nb)), 0)))
    if f == 0:
        out.append((('F',), (blocks, 1)))
    for b, b2 in itertools.combinations(range(n), 2):
        (T, e), (T2, e2) = blocks[b], blocks[b2]
        nb = [blocks[t] for t in range(n) if t not in (b, b2)] + [(tuple(sorted(T + T2)), e + e2)]
        out.append((('M', b, b2), (tuple(sorted(nb)), f)))
    seen = {}
    res = []
    for d, r in out:
        c = concretize(r, S)
        if not in_S(c, a): continue
        if c in seen: continue
        seen[c] = d
        res.append((d, r, c))
    return res

def surjections(blues_src, blues_tgt):
    """maps from source blocks to target slots, onto, with blue counts adding up exactly"""
    n, m = len(blues_src), len(blues_tgt)
    for s in itertools.product(range(m), repeat=n):
        if len(set(s)) != m: continue
        tot = [0]*m
        for i, j in enumerate(s): tot[j] += blues_src[i]
        if tot == list(blues_tgt): yield s

SHAPES = [(3,), (2, 1), (1, 1, 1)]

def candidates(u, v, a):
    """Common upper bounds of the concrete elements u, v in S_a that are minimal for their combinatorial data
    (Lemma U of NOTES.md): returns dict key -> concrete element.  Every common upper bound y in S_a of u, v
    lies above one of them."""
    (Bu, fu), (Bv, fv) = u, v
    res = {}
    for shape in SHAPES:
        if len(shape) > min(len(Bu), len(Bv)): continue
        for su in surjections([c for r, c in Bu], shape):
            for sv in surjections([c for r, c in Bv], shape):
                for fy in (0, 1):
                    optu = [None] if fu == 0 else (['flag'] if fy == 1 else []) + list(range(len(shape)))
                    optv = [None] if fv == 0 else (['flag'] if fy == 1 else []) + list(range(len(shape)))
                    for cu in optu:
                        for cv in optv:
                            lu = [0]*len(shape); lv = [0]*len(shape)
                            for i, j in enumerate(su): lu[j] += Bu[i][0]
                            for i, j in enumerate(sv): lv[j] += Bv[i][0]
                            if isinstance(cu, int): lu[cu] += 2
                            if isinstance(cv, int): lv[cv] += 2
                            l = [max(p, q) for p, q in zip(lu, lv)]
                            for bumped in minimal_valid(l, shape):
                                el = (tuple(sorted(zip(bumped, shape))), fy)
                                if in_S(el, a):
                                    res[(shape, su, sv, fy, cu, cv, tuple(bumped))] = el
    return res

def minimal_valid(l, shape):
    """minimal value vectors >= l (componentwise) whose element satisfies the support conditions"""
    if shape == (3,):
        return [[max(l[0], 1)]]
    if shape == (2, 1):
        return [list(l)]
    ones = [i for i in range(3) if l[i] == 1]
    if len(ones) <= 1: return [list(l)]
    out = []
    for keep in ones:
        m = list(l)
        for i in ones:
            if i != keep: m[i] = 2
        out.append(m)
    return out

def candidates_rel(urel, vrel, S, a):
    """as candidates(), but for relative elements; keys refer to block positions of the relative forms,
    so they are combinatorial (independent of the concrete values)."""
    (Bu, fu), (Bv, fv) = urel, vrel
    val = lambda T, e: sum(S[i][0] for i in T) + e
    blu = lambda T: sum(S[i][1] for i in T)
    res = {}
    for shape in SHAPES:
        if len(shape) > min(len(Bu), len(Bv)): continue
        for su in surjections([blu(T) for T, e in Bu], shape):
            for sv in surjections([blu(T) for T, e in Bv], shape):
                for fy in (0, 1):
                    optu = [None] if fu == 0 else (['flag'] if fy == 1 else []) + list(range(len(shape)))
                    optv = [None] if fv == 0 else (['flag'] if fy == 1 else []) + list(range(len(shape)))
                    for cu in optu:
                        for cv in optv:
                            lu = [0]*len(shape); lv = [0]*len(shape)
                            for i, j in enumerate(su): lu[j] += val(*Bu[i])
                            for i, j in enumerate(sv): lv[j] += val(*Bv[i])
                            if isinstance(cu, int): lu[cu] += 2
                            if isinstance(cv, int): lv[cv] += 2
                            l = [max(p, q) for p, q in zip(lu, lv)]
                            for bumped in minimal_valid(l, shape):
                                el = (tuple(sorted(zip(bumped, shape))), fy)
                                if in_S(el, a):
                                    res[(shape, su, sv, fy, cu, cv, tuple(b - c for b, c in zip(bumped, l)))] = el
    return res

def state_signature(x, a, leq=smodel.leq):
    """everything axiom (ii), the sets F_j and the atom list depend on, in combinatorial terms"""
    S = slots_of(x)
    atoms = moves(base_rel(x), S, a)
    covs = [moves(r, S, a) for d, r, c in atoms]
    p1 = tuple(d for d, r, c in atoms)
    p2 = tuple(tuple(d2 for d2, r2, c2 in cv) for cv in covs)
    p3 = tuple(tuple(tuple(leq(ak, c2) for d2, r2, c2 in covs[j]) for j in range(len(atoms))) for dk, rk_, ak in atoms)
    p4 = []
    for i in range(len(atoms)):
        for j in range(len(atoms)):
            if i == j: continue
            cand = candidates_rel(atoms[i][1], atoms[j][1], S, a)
            p4.append(tuple(sorted(((repr(k), tuple(leq(c2, y) for d2, r2, c2 in covs[j])) for k, y in cand.items()))))
    return (p1, p2, p3, tuple(p4))

def trunc(v, C): return max(-C, min(C, v))

def pattern(x, a, Cd, Cs):
    S = slots_of(x); B, f = x
    s = a - sum(r for r, c in B) - 2*f
    rs = [r for r, c in S]
    if len(S) == 3:
        d = {(i, j): rs[j] - rs[i] for i in range(3) for j in range(3) if i < j}
        obs = tuple(trunc(r, Cd) for r in rs) + tuple(trunc(d[k], Cd) for k in sorted(d)) + (trunc(s, Cs),) + tuple(trunc(d[k] - s, Cs) for k in sorted(d))
    else:
        obs = tuple(trunc(r, Cd) for r in rs) + (trunc(s, Cs),)
    return (len(S), f, obs)
