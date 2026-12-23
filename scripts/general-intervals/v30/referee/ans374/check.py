"""Independent definition-based referee checks; imports only prior referee code."""
import sys
sys.dont_write_bytecode = True
import importlib.util
import itertools as it
import json
import time
from pathlib import Path

spec = importlib.util.spec_from_file_location('ref372', '../../../v29/referee/ans372/check.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)


def verify(A, B, X, Y, units, psi, unit_maps):
    assert c.admissible(A, X) and c.admissible(B, Y)
    S, T = c.System(A, X), c.System(B, Y)
    for P, L in ((S, [u for u, v in units]), (T, [v for u, v in units])):
        assert all(P.unit(U) for U in L)
        assert all(not c.overlap(E, F) for i, U in enumerate(L)
                   for V in L[i+1:] for E in U for F in V)
    core = lambda P, L: {m for m in P.M if not any(c.inside(m, E) for U in L for E in U)}
    assert set(psi) == core(S, [u for u, v in units])
    assert set(psi.values()) == core(T, [v for u, v in units])
    assert len(set(psi.values())) == len(psi)
    for E in psi:
        left = {c.canon(psi[m] for m in f) for f in c.partitions(E) if all(m in psi for m in f)}
        right = {f for f in c.partitions(psi[E]) if all(m in psi.values() for m in f)}
        assert left == right
    for (U, V), a in zip(units, unit_maps):
        DU = {f for f in S.D if c.below(f, U)}
        DV = {f for f in T.D if c.below(f, V)}
        assert set(a) == DU and set(a.values()) == DV and len(a) == len(DV)
        assert all(c.below(f, h) == c.below(a[f], a[h]) for f in DU for h in DU)
    phi = {}
    for k in S.D:
        parts = [S.restrict(k, U) for U, V in units]
        rest = c.sub(k, c.canon(m for p in parts for m in p))
        phi[k] = c.canon(tuple(psi[m] for m in rest) +
                         tuple(m for p, a in zip(parts, unit_maps) for m in a[p]))
    assert set(phi.values()) == T.D and len(phi) == len(T.D)
    assert {phi[r] for r in S.R} == T.R
    inv = {k: f for f, k in T.e.items()}
    alpha = {f: inv[phi[S.e[f]]] for f in A.D}
    assert all(A.order[f, h] == B.order[alpha[f], alpha[h]] and
               (A.sig[f] == A.sig[h]) == (B.sig[alpha[f]] == B.sig[alpha[h]])
               for f in A.D for h in A.D)
    EX = {p for g in X for p in c.expansion(g)}
    EY = {p for g in Y for p in c.expansion(g)}
    qi = not any(psi[p] in EY for p in EX if p in psi)
    qii = not any(set(U) & EX and set(V) & EY for U, V in units)
    return S, T, alpha, qi, qii


def necessity():
    A = c.Model((1,1,1,3,3,5), (7,7))
    g, h = (1,1,5), (1,3,3)
    p, q, r, s = (1,1), (1,3), (1,5), (3,3)
    X = frozenset((g,h))
    perm = {p:q, q:p, r:r, s:s}
    units = [((m,), (perm[m],)) for m in sorted(perm)]
    unit_maps = [{():(), U:V} for U, V in units]
    S, T, alpha, qi, qii = verify(A,A,X,X,units,{},unit_maps)
    assert qi and not qii and len(A.D) == 16
    O = c.System(A, frozenset())
    assert O.units == []
    f, k = c.canon((r,h)), c.canon((g,s))
    assert A.sig[f] == A.sig[k] and f not in A.R and k not in A.R
    assert alpha[(g,)] == c.canon((q,r))
    assert alpha[f] == k and alpha[k] == f
    assert A.R == frozenset({c.canon((g,h))})
    equivalent_distinct = {(a,b) for a,b in it.combinations(sorted(A.D),2)
                          if A.sig[a] == A.sig[b]}
    assert equivalent_distinct == {tuple(sorted((f,k)))}
    return {'W':A.W, 'y':A.y, 'realizations':sorted(A.R), 'groups':len(A.M),
            'families':len(A.D), 'ordered_pairs':len(A.D)**2,
            'Q_U_i':qi, 'Q_U_ii':qii, 'original_units':O.units,
            'rewritten_unit_pairs':units, 'equivalence_witness':[f,k],
            'distinct_nonsingleton_equivalence_classes':1,
            'nonsimple_image':alpha[(g,)]}


def flip_power(f, u):
    z = c.Counter(f)
    a, b = (u,)*3, (u,)*2
    if z[a]:
        z[a] -= 1; z[b] += 2
    elif z[b] >= 2:
        z[b] -= 2; z[a] += 1
    return c.canon(z.elements())


def positive():
    g, power = (1,1,3), (100,)*4
    S0, T0 = (10000,30000), (1000000,3000000)
    P, V = (7,11), (1000000,1000001)
    h = (100000000,100000000,300000000)
    A = c.Model(g+power+S0+T0, tuple(map(sum,(g,power,S0,T0))))
    B = c.Model(P+power+V+h, tuple(map(sum,(P,power,V,h))))
    X, Y = frozenset({g}), frozenset({h})
    U, U1 = c.canon(((1,1),power)), c.canon((P,power))
    SX = c.System(A,X)
    a = {}
    for f in SX.D:
        if c.below(f,U):
            a[f] = c.canon(P if m == (1,1) else m for m in flip_power(f,100))
    hp, hq = c.expansion(h)
    psi = {(1,3):V, S0:hp, T0:hq}
    S, T, alpha, qi, qii = verify(A,B,X,Y,[(U,U1)],psi,[a])
    assert qi and qii
    assert alpha[((100,)*3,)] == ((100,100),(100,100))
    assert not c.nstar(A,B,alpha)
    new_units = [(c.canon((g,power)), c.canon((P,power,V))),
                 (c.canon((S0,T0)), (h,))]
    OA, OB = c.System(A,frozenset()), c.System(B,frozenset())
    for Z, Z1 in new_units:
        assert OA.unit(Z) and OB.unit(Z1)
        for f in A.D:
            assert OB.restrict(alpha[f],Z1) == alpha[OA.restrict(f,Z)]
    for f in A.D:
        parts = [OA.restrict(f,Z) for Z,Z1 in new_units]
        rest = c.sub(f,c.canon(m for p in parts for m in p))
        assert not rest
        assert c.canon(m for p in parts for m in alpha[p]) == alpha[f]
    return {'A_W':A.W, 'A_y':A.y, 'B_W':B.W, 'B_y':B.y,
            'families':[len(A.D),len(B.D)], 'realizations':[len(A.R),len(B.R)],
            'ordered_pairs':len(A.D)**2,'old_units':[(U,U1)],
            'Q_U_i':qi,'Q_U_ii':qii,'new_units':new_units,
            'nonmemberwise_image':alpha[((100,)*3,)], 'Nstar':False}


def local_orders():
    result = []
    for W, expected in (((1,1,1,5),2), ((1,1,1,1),2), ((1,1,1,1,1),4)):
        A = c.Model(W,(sum(W),))
        autos = c.maps(A,A)
        assert len(autos) == expected
        assert all(any(len(f)==1 and len(a[f])!=1 for f in A.D)
                   for a in autos if any(a[f]!=f for f in A.D))
        result.append({'shape':sorted(c.Counter(W).values()),'elements':len(A.D),
                       'automorphisms':len(autos)})
    return result


start = time.monotonic()
out = {'necessity_of_ii':necessity(), 'nonmemberwise_positive':positive(),
       'local_automorphism_orders':local_orders()}
out['elapsed_seconds'] = time.monotonic()-start
Path('check_results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
