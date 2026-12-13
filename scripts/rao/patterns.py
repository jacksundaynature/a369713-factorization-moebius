"""Realizable truncated patterns of D-shaped states (Box Lemma of NOTES.md section 7).
Variables: r1 >= 0, g = r2 - r1 >= 0, h = r3 - r2 >= 0, s >= 0.
Observables: r1, r1+g, r1+g+h, g, h, g+h (truncated at Cd); s, g-s, h-s, g+h-s (truncated at Cs).
Every realizable pattern is realized with r1 <= Cd, s <= 6*Cs + 1, g, h <= 2*(s + Cs)."""
import numpy as np, sys

def pat_arrays(r1, g, h, s, Cd, Cs):
    T = lambda v, C: np.clip(v, -C, C)
    return np.stack([T(r1, Cd), T(r1+g, Cd), T(r1+g+h, Cd), T(g, Cd), T(h, Cd), T(g+h, Cd),
                     T(s, Cs), T(g-s, Cs), T(h-s, Cs), T(g+h-s, Cs)], axis=-1)

def scan(Cd, Cs, keep_rep=True):
    """dict pattern-tuple -> representative (r1,g,h,s) with minimal g+h+s"""
    smax = 6*Cs + 1
    reps = {}
    G = np.arange(0, 2*(smax + Cs) + 1)
    gg, hh = np.meshgrid(G, G, indexing='ij')
    gg = gg.ravel(); hh = hh.ravel()
    for s in range(smax + 1):
        gmax = 2*(s + Cs)
        m = (gg <= gmax) & (hh <= gmax)
        g = gg[m]; h = hh[m]
        for r1 in range(Cd + 1):
            P = pat_arrays(np.full_like(g, r1), g, h, np.full_like(g, s), Cd, Cs)
            u, idx = np.unique(P, axis=0, return_index=True)
            for row, i in zip(map(tuple, u.tolist()), idx):
                cand = (r1, int(g[i]), int(h[i]), s)
                if row not in reps or sum(cand[1:]) < sum(reps[row][1:]):
                    reps[row] = cand
    return reps

if __name__ == '__main__':
    Cd, Cs = int(sys.argv[1]), int(sys.argv[2])
    reps = scan(Cd, Cs)
    mx = [max(v[i] for v in reps.values()) for i in range(4)]
    print('Cd', Cd, 'Cs', Cs, 'patterns', len(reps), 'max representative coords (r1,g,h,s)', mx)
