"""Brute-force tests of local.py: (1) moves = covers in S_a; (2) Lemma U: candidates are common upper bounds,
and every common upper bound lies above a candidate."""
import sys, itertools, smodel, local
from rao import build
a = int(sys.argv[1])
E, rk, up, cov = build(a)
bad = 0
for x in E:
    S = local.slots_of(x)
    mv = local.moves(local.base_rel(x), S, a)
    if sorted(c for d, r, c in mv) != sorted(cov[x]): bad += 1; print('moves mismatch', smodel.name(x))
print('moves ok' if not bad else 'moves BAD')
npairs = 0; bad = 0
for x in E:
    cs = cov[x]
    for u, v in itertools.permutations(cs, 2):
        npairs += 1
        cand = local.candidates(u, v, a)
        common = up[u] & up[v]
        for k, y in cand.items():
            if y not in common: bad += 1; print('cand not common', smodel.name(x), smodel.name(u), smodel.name(v), smodel.name(y), k); break
        cv = set(cand.values())
        for y in common:
            if not any(y == c or y in up[c] for c in cv): bad += 1; print('uncovered', smodel.name(x), smodel.name(u), smodel.name(v), smodel.name(y)); break
print('pairs', npairs, 'errors', bad)
