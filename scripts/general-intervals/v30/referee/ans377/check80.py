"""Definition-based reconstruction of Example 35.13; no author imports."""
import importlib.util
import itertools as it
import json
import sys
from collections import defaultdict
from pathlib import Path
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('referee_primitives', '../../../v29/referee/ans372/check.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)

g, L = (1, 1, 3), (100,) * 4
S, T = (10000, 30000), (1000000, 3000000)
P, V, h = (7, 11), (1000000, 1000001), (100000000, 100000000, 300000000)
RA, RB = c.canon((g, L, S, T)), c.canon((P, L, V, h))
A, B = (c.Model(c.content(R), tuple(map(sum, R))) for R in (RA, RB))
assert A.R == {RA} and B.R == {RB} and len(A.D) == len(B.D) == 80
X, Y = frozenset({g}), frozenset({h})
assert c.admissible(A, X) and c.admissible(B, Y)
SX, SY = c.System(A, X), c.System(B, Y)
OA, OB = c.System(A, frozenset()), c.System(B, frozenset())
psi = {(1, 3): V, S: (10**8, 10**8), T: (10**8, 3*10**8)}
oldU, oldV = c.canon(((1, 1), L)), c.canon((P, L))
assert oldU in SX.units and oldV in SY.units
swap = {((100,)*3,): ((100, 100), (100, 100)),
        ((100, 100), (100, 100)): ((100,)*3,)}
def local(f):
    rest = c.canon(m for m in f if m != (1, 1))
    return c.canon(swap.get(rest, rest) + ((P,) if (1, 1) in f else ()))
phi = {}
invY = {v: f for f, v in SY.e.items()}
for f in SX.D:
    part = SX.restrict(f, oldU)
    rest = c.sub(f, part)
    phi[f] = c.canon(local(part) + tuple(psi[m] for m in rest))
alpha = {f: invY[phi[SX.e[f]]] for f in A.D}
assert set(alpha.values()) == B.D
assert all(A.order[f, k] == B.order[alpha[f], alpha[k]] and
           (A.sig[f] == A.sig[k]) == (B.sig[alpha[f]] == B.sig[alpha[k]])
           for f in A.D for k in A.D)
EX, EY = set(c.expansion(g)), set(c.expansion(h))
assert not any(psi[m] in EY for m in EX if m in psi)
assert set(oldU) & EX and not set(oldV) & EY
assert c.nstar(A, B, alpha) is None

# Construct the pair graph directly by its bipartite edge definition.
adj = defaultdict(set)
for E in RA:
    for F in RB:
        if any(c.inside(alpha[(p,)][0], F)
               for p in set(c.canon(z) for z in it.combinations(E, 2))):
            adj[0, E].add((1, F))
            adj[1, F].add((0, E))
components = []
todo = set(adj)
while todo:
    seen, pending = set(), [min(todo)]
    while pending:
        z = pending.pop()
        if z in seen:
            continue
        seen.add(z)
        pending.extend(adj[z] - seen)
    todo -= seen
    components.append(seen)
inverse = {v: f for f, v in alpha.items()}
badA = {m for m in A.M if len(alpha[(m,)]) != 1}
badB = {m for m in B.M if len(inverse[(m,)]) != 1}
units = []
for comp in components:
    U = c.canon(E for side, E in comp if side == 0)
    Z = c.canon(E for side, E in comp if side == 1)
    assert any(c.inside(m, E) for m in badA for E in U) or any(
        c.inside(m, F) for m in badB for F in Z)
    assert U in OA.units and Z in OB.units and alpha[U] == Z
    units.append((U, Z))
expected = [((g,), c.canon((P, V))), ((L,), (L,)), (c.canon((S, T)), (h,))]
assert set(units) == set(expected)
for f in A.D:
    parts = [OA.restrict(f, U) for U, Z in units]
    assert c.canon(m for p in parts for m in p) == f
    assert c.canon(m for p in parts for m in alpha[p]) == alpha[f]
    for U, Z in units:
        assert OB.restrict(alpha[f], Z) == alpha[OA.restrict(f, U)]

# Exhaust all ordinary compatible unit systems and verify the entire formula.
eligible = [U for U in OA.units if alpha[U] in OB.units]
systems = []
for subset in c.subsets(eligible):
    us = sorted(subset)
    vs = [alpha[U] for U in us]
    if any(c.overlap(E, F) for i, U in enumerate(us) for Z in us[i+1:]
           for E in U for F in Z):
        continue
    if any(c.overlap(E, F) for i, U in enumerate(vs) for Z in vs[i+1:]
           for E in U for F in Z):
        continue
    kernel = {m for m in A.M if not any(c.inside(m, E) for U in us for E in U)}
    if any(len(alpha[(m,)]) != 1 for m in kernel):
        continue
    if not all(c.canon(tuple(m for U in us for m in alpha[OA.restrict(f, U)]) +
                       tuple(alpha[(m,)][0] for m in f if m in kernel)) == alpha[f]
               for f in A.D):
        continue
    systems.append(us)
    assert all(any(c.inside(U, Z) for Z in us) for U, _ in expected)
assert systems and sorted(U for U, _ in expected) in systems
out = {'families': [len(A.D), len(B.D)], 'realizations': [len(A.R), len(B.R)],
       'ordered_family_pairs': len(A.D)**2,
       'ordinary_units': [len(OA.units), len(OB.units)],
       'smallest_unit_pairs': sorted(units),
       'all_compatible_systems_satisfying_formula': len(systems),
       'bad_groups_source': sorted(badA), 'bad_groups_target': sorted(badB),
       'Q_U': True, 'Nstar': False}
Path('check80_results.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps(out, indent=2))
