"""Empirical cross-check of the Box Lemma: patterns found in a much larger box equal those in the proven box."""
import sys, numpy as np, pickle, sym
Cd, Cs = int(sys.argv[1]), int(sys.argv[2])
small = set(p for p in pickle.load(open('types_%d_%d.pkl' % (Cd, Cs), 'rb')) if p[0] == 3)
big = set()
T = lambda v, C: np.clip(v, -C, C)
S = 6*Cs + 3*Cd
for fx in (0, 1):
    for s in range(S + 1):
        G = np.arange(0, s + 3*Cs + 3)
        g, h = [m.ravel() for m in np.meshgrid(G, G, indexing='ij')]
        for r0 in range(Cd + 3):
            r1 = r0 + g; r2 = r1 + h
            ok = (int(r0 == 1) + (r1 == 1).astype(int) + (r2 == 1).astype(int)) < 2
            P = np.stack([T(r0 + 0*g, Cd), T(r1, Cd), T(r2, Cd), T(g, Cd), T(h, Cd), T(g + h, Cd),
                          T(s + 0*g, Cs), T(g - s, Cs), T(h - s, Cs), T(g + h - s, Cs)], axis=-1)[ok]
            for row in np.unique(P, axis=0).tolist(): big.add((3, fx, tuple(row)))
print('Cd', Cd, 'Cs', Cs, 'proven box', len(small), 'large box', len(big), 'equal', small == big)
