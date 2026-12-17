"""Step 4 of the proof of Theorem 5.2: isomorphisms from the down-set of <u^k v^e> to that of <u^2, u^(k-1) v^e>
that commute with adding a member uv and preserve 'has a member uv'."""
from posets import interval, isomorphisms, realizations, families, element, total
u, v = (1, 0), (0, 1); uv = tuple(sorted((u, v)))
for k in (3, 4):
    for e in (0, 1):
        G = (u,) * k + (v,) * e; H = ((u, u), (u,) * (k - 1) + (v,) * e)
        W1, y1 = G, (total(G),); W2, y2 = H[0] + H[1], tuple(total(h) for h in H)
        D1, D2 = families(realizations(W1, y1)), families(realizations(W2, y2))
        e1 = {z: element(W1, z) for z in D1}; f2 = {element(W2, z): z for z in D2}
        assert len(set(e1.values())) == len(D1) and len(f2) == len(D2)
        n = good = 0
        for m in isomorphisms(interval(W1, y1), interval(W2, y2)):
            n += 1; phi = {z: f2[m[e1[z]]] for z in D1}; plus = lambda z: tuple(sorted(z + (uv,)))
            good += all((uv in z) == (uv in phi[z]) for z in D1) and all(phi[plus(z)] == plus(phi[z]) for z in D1 if plus(z) in D1)
        print('k', k, 'eps', e, 'elements', len(D1), len(D2), 'isomorphisms', n, 'compatible', good)
        assert good
