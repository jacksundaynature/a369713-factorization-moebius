"""The numbers in Examples 6.1 and 6.2, in Remark 2.7 and at the end of Section 7."""
from posets import *
u, v = (1, 0), (0, 1)
def report(name, W, y):
    R = realizations(W, y); I = interval(W, y)
    print(name, 'levels', [len(l) for l in I[0]], 'elements', sum(map(len, I[0])), 'realizations', len(R), '|M|', len(groups(R)), 'sum-free', sum_free(W, y))
    return I
A = report('6.1 (W,y)  ', [u] * 4 + [v] * 2 + [(0, 2)] * 2 + [(0, 3)], [(3, 1), (0, 4), (1, 4)])
B = report("6.1 (W',y')", [u] * 5 + [v] * 2 + [(0, 2)] * 2 + [(0, 3)], [(2, 0), (2, 1), (0, 4), (1, 4)])
print('isomorphic', bool(iso(A, B)))
o = lambda l: [(x,) for x in l]
W, y = o([3, 4, 4, 4, 5]), o([8, 12]); I = report('6.2', W, y)
R = realizations(W, y); D = families(R); M = sorted(groups(R), key=lambda g: (len(g), g)); el = {z: element(W, z) for z in D}
simple = {el[z] for z in D if len(z) == 1}
# local gluings of (W,y) to itself: bijections of M that preserve D (packing), the realizations, the order and equality of elements
ind = set()
auts = list(isomorphisms(I, I))
by = {el[(g,)]: g for g in M}
for a in auts:
    assert {a[s] for s in simple} == simple
    psi = {g: by[a[el[(g,)]]] for g in M}; im = lambda z: tuple(sorted(psi[g] for g in z))
    if all(len(psi[g]) == len(g) for g in M) and {im(z) for z in D} == D and all(a[el[z]] == el[im(z)] for z in D): ind.add(tuple(sorted(psi.items())))
print('automorphisms', len(auts), 'all preserve simple elements; given by applying a map of groups to families:', len(ind))
C = report('7 (2 can replace 1+1)', o([1] * 6 + [2]), o([2, 2, 4])); E = report('7 (second)', o([1] * 6 + [3]), o([2, 2, 5]))
print('isomorphic', bool(iso(C, E)))
F = report('2.7 (W,y)', [(0, 1)] * 2 + [(0, 3)] + [(1, 1)] * 2 + [(2, 0), (2, 1)], [(2, 2), (2, 3), (2, 3)])
G = report("8 (W',y')", [(0, 1)] * 3 + [(0, 3)] + [(1, 1)] * 2 + [(2, 1)], [(0, 4), (2, 2), (2, 3)])
F2 = report('2.7 (W2,y2)', [(0, 1)] * 2 + [(1, 1)] * 2 + [(2, 1)], [(2, 2), (2, 3)])
print('isomorphic', bool(iso(F, G)))
