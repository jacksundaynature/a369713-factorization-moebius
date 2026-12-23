"""Independent finite checks for REQ-373; no author modules are imported."""
import sys
sys.dont_write_bytecode = True
import importlib.util
import itertools as it
import json
import time
from pathlib import Path

spec = importlib.util.spec_from_file_location('ref372', '../ans372/check.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)

def flip4(f, u):
    z = c.Counter(f)
    a, b = (u,)*3, (u,)*2
    if z[a]:
        z[a] -= 1
        z[b] += 2
    elif z[b] >= 2:
        z[b] -= 2
        z[a] += 1
    return c.canon(z.elements())

def local(B, target, flip):
    D = c.partitions(B)
    E = frozenset(c.canon(g for p in ps for g in p)
                  for ps in it.product(*(c.partitions(g) for g in target)))
    assert len(D) == len(E)
    order = {(f,h):c.below(f,h) for f in D for h in D}
    autos = []
    N = sorted(D)
    for p in it.permutations(N):
        a = dict(zip(N,p))
        if all(order[f,h] == order[a[f],a[h]] for f in N for h in N):
            autos.append(a)
    a = {f:flip(f) for f in D}
    assert a in autos and len(autos) == 2
    assert all((f == a[f]) == (flip(f) == f) for f in D)
    # Exhibit the R2 order isomorphism without prescribing its choice.
    iso_count = 0
    for p in it.permutations(sorted(E)):
        t = dict(zip(N,p))
        if all(order[f,h] == c.below(t[f],t[h]) for f in N for h in N):
            iso_count += 1
    assert iso_count == 2
    return {'elements':len(D), 'automorphisms':len(autos),
            'R2_isomorphisms':iso_count,
            'moved_elements':[f for f in N if a[f] != f]}

def o3():
    P = c.Model((3,3,4,4,5,5,5,5,5),(8,11,20))
    g,h = (3,3,5),(3,4,4)
    p,q = (4,4),(3,5)
    U = ((5,5,5,5),)
    X = frozenset((g,h))
    assert c.admissible(P,X)
    S = c.System(P,X)
    assert S.unit(U)
    core = {m for m in S.M if not any(c.inside(m,E) for E in U)}
    psi = {m:(q if m==p else p if m==q else m) for m in core}
    assert set(psi.values()) == core
    for T in core:
        lhs = {c.canon(psi[m] for m in f) for f in c.partitions(T)
               if all(m in core for m in f)}
        rhs = {f for f in c.partitions(psi[T]) if all(m in core for m in f)}
        assert lhs == rhs
    inv = {v:k for k,v in S.e.items()}
    phi = {}
    for k in S.D:
        inside = S.restrict(k,U)
        kernel = c.sub(k,inside)
        phi[k] = c.canon(tuple(psi[m] for m in kernel)+flip4(inside,5))
    assert set(phi.values()) == S.D
    assert {phi[r] for r in S.R} == S.R
    a = {f:inv[phi[S.e[f]]] for f in P.D}
    assert all(a[a[f]]==f for f in P.D)
    assert all(a[r]==r for r in P.R)
    assert all(P.order[f,t] == P.order[a[f],a[t]] and
               (P.sig[f]==P.sig[t]) == (P.sig[a[f]]==P.sig[a[t]])
               for f in P.D for t in P.D)
    assert a[(p,)] == (q,) and a[(q,)] == (p,)
    assert a[((5,5,5),)] == ((5,5),(5,5))
    original = c.System(P,frozenset())
    assert not any(any(c.inside(g,E) for E in V) for V in original.units)
    assert len(a[(g,)]) == 2
    assert not c.nstar(P,P,a)
    assert not c.admissible(P,frozenset({(5,5,5)}))
    assert psi[q] == p
    assert q in c.expansion(g) and p in c.expansion(h)
    return {'realizations':sorted(P.R),'groups':len(P.M),'families':len(P.D),
            'ordered_family_pairs':len(P.D)**2,
            'rewritten_units':S.units,'original_units':original.units,
            'kernel_bijection':sorted(psi.items()),
            'nonsimple_class_images':[(g,a[(g,)]),(h,a[(h,)])],
            'checks':'R formula, packing, equivalence, fixed realizations, not N*, not Bprime, violates Q: PASS'}

def f4_exception():
    P = c.Model((8,9,9,9,9,11,14,14,14,15,15),(23,29,36,39))
    a = {f:flip4(f,9) for f in P.D}
    assert set(a.values()) == P.D
    assert all(a[a[f]] == f for f in P.D)
    assert all(a[r] == r for r in P.R)
    assert all(P.order[f,h] == P.order[a[f],a[h]] and
               (P.sig[f]==P.sig[h]) == (P.sig[a[f]]==P.sig[a[h]])
               for f in P.D for h in P.D)
    candidates = sorted(g for g in P.M if c.shape(g))
    admissibles = [X for X in c.subsets(candidates) if c.admissible(P,X)]
    systems = {X:c.System(P,X) for X in admissibles}
    witnesses = []
    for X in admissibles:
        for Y in admissibles:
            S,T = systems[X],systems[Y]
            b = {S.e[f]:T.e[a[f]] for f in P.D}
            w = c.necessary_unit_obstruction(S,T,b)
            assert w is not None
            witnesses.append((sorted(X),sorted(Y),w))
    return {'realizations':sorted(P.R),'families':len(P.D),
            'ordered_family_pairs':len(P.D)**2,
            'admissible_sets':[sorted(X) for X in admissibles],
            'rejected_R_presentations':len(witnesses),
            'obstructions':witnesses,'Rplus':'not tested'}

start = time.monotonic()
out = {'V31':local((1,1,1,2),((1,1),(1,1,2)),lambda f:c.flip(f,1,2)),
       'V4':local((1,1,1,1),((1,1),(1,1,1)),lambda f:flip4(f,1)),
       'O3':o3(), 'F4_exception':f4_exception()}
out['elapsed_seconds'] = time.monotonic()-start
Path('check_results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:{q:v for q,v in r.items() if q not in
                    ('obstructions','rewritten_units','original_units','admissible_sets')}
                  if isinstance(r,dict) else r for k,r in out.items()},indent=2))
