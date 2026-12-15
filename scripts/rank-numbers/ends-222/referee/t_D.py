"""Theorem D: K_(b',1) = K_b' K_(1) as matrices; the (2,2) non-example."""
from ref import kernel
def matK(beta, kmax, rmax):
    K, _ = kernel(beta); return lambda k, r: K(k, r)
K1 = lambda s, r: r * (s == r) + (s == r + 1)
bad = 0; tested = 0
for bp in [(1,), (2,), (3,), (2, 1), (4,), (2, 2), (3, 2), (5,), (3, 3), (4, 2, 1), (2, 2, 2)]:
    Ka = matK(bp + (1,), 0, 0); Kb = matK(bp, 0, 0); b = sum(bp)
    for r in range(1, 9):
        for k in range(1, r + b + 3):
            lhs = Ka(k, r); rhs = sum(Kb(k, s) * K1(s, r) for s in range(1, k + 2))
            tested += 1; bad += (lhs != rhs)
print("composition entries tested", tested, "mismatches", bad)
K22, _ = kernel((2, 2)); K2, _ = kernel((2,))
print("K_(2,2)(.,1)      =", [K22(k, 1) for k in range(1, 6)])
print("(K_(2)K_(2))(.,1) =", [sum(K2(k, s) * K2(s, 1) for s in range(1, 8)) for k in range(1, 6)])
