"""ANS-276 section 3.4: the five pairs A, A~, C, B~, B.  Usage: python3 check34.py"""
from ref276 import Pair, poset_of, iso, replace, c1, c2, c3, key

pairs = {
    'A': ((3,) * 5 + (4,) * 3, (6, 9, 12)),
    'At': ((1,) * 5 + (10,) * 3, (2, 3, 30)),
    'C': ((1,) * 4 + (10,) * 3, (4, 30)),
    'Bt': ((1,) * 4 + (10,) * 4, (4, 20, 20)),
    'B': ((3,) * 4 + (4,) * 4, (8, 8, 12)),
    'S': ((3,) * 5 + (4,) * 4, (6, 8, 8, 9)),
}
P = {k: Pair(*v) for k, v in pairs.items()}
Q = {k: poset_of(*v) for k, v in pairs.items()}
for k in pairs:
    print(k, 'rho', P[k].rho, 'reals', [tuple(c for c in R if len(c) > 1) for R in P[k].reals],
          'size', P[k].size(), Q[k].size(), 'VI', P[k].value_injective(), 'sumfree', P[k].sumfree,
          'reduced', P[k].reduced)
C = P['C']
for g in [(1, 4, None), (10, 3, None)]:
    W2, y2 = replace(C.W, C.y, [g])
    P2 = Pair(W2, y2)
    print('in C: group', g, 'C1', c1(C, *g), 'C2', c2(C, *g), 'C3', c3(P2, *g), '->', W2, y2)
print('At == replace(C,1^4):', replace(C.W, C.y, [(1, 4, None)]) == (key(pairs['At'][0]), key(pairs['At'][1])))
print('Bt == replace(C,10^3):', replace(C.W, C.y, [(10, 3, None)]) == (key(pairs['Bt'][0]), key(pairs['Bt'][1])))
# local gluings by relabelling 3->1, 4->10 (both sides value-injective, so (c) reduces to D <-> D')
lab = {3: 1, 4: 10}
for s, t in [('A', 'At'), ('B', 'Bt')]:
    psi = {g: key(lab[x] for x in g) for g in P[s].M}
    okM = set(psi.values()) == P[t].M and len(set(psi.values())) == len(psi)
    okR = {key(key(lab[x] for x in c) for c in R) for R in P[s].reals} == set(P[t].reals)
    okD = {key(psi[g] for g in z) for z in P[s].D()} == P[t].D()
    print('relabel', s, '->', t, 'M bijection', okM, 'realizations', okR, 'D', okD,
          'both VI', P[s].value_injective() and P[t].value_injective())
for s, t in [('A', 'At'), ('At', 'C'), ('C', 'Bt'), ('Bt', 'B'), ('A', 'B')]:
    print('actual iso', s, t, iso(Q[s], Q[t]) is not None)
# inverse replacement candidates in A and At: merge u^2 and u^{k-1}v^eps
for name in ['A', 'At', 'B', 'Bt']:
    Pn = P[name]
    R = [c for c in Pn.reals[0] if len(c) > 1]
    found = []
    for i in range(len(R)):
        for j in range(len(R)):
            if i == j or R[i] != (R[i][0],) * 2:
                continue
            u = R[i][0]
            G = key(R[i] + R[j])
            from collections import Counter
            cG = Counter(G)
            k = cG[u] - 1
            others = [x for x in cG if x != u]
            if k not in (3, 4) or len(others) > 1 or (others and cG[others[0]] != 1):
                continue
            v = others[0] if others else None
            W0 = list(Pn.W); W0.remove(u)
            y0 = list(Pn.y); y0.remove(sum(R[i])); y0.remove(sum(R[j])); y0.append(sum(G) - u)
            P0 = Pair(W0, y0)
            sep = P0.reals and c1(P0, u, k, v) and c2(P0, u, k, v) and c3(Pn, u, k, v)
            found.append(((u, k, v), key(W0), key(y0), bool(sep)))
    print('inverse replacements from', name, found)
