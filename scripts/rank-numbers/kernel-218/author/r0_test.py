"""Criterion (WY) when the index r=0 (kernel column W_k(beta)) is allowed: fails iff core row fails (tested cores)."""
from core import kernel_poly_coeffs, W
from wy import check
for beta in [(3,), (4,), (4, 4), (2, 2, 1)]:
    K1 = kernel_poly_coeffs(beta)
    K = lambda k, r, K1=K1, beta=beta: W(beta, k) if r == 0 else K1(k, r)
    Ks = lambda k, r: K(k-1, r-1) if r >= 1 else 0   # shift indices by one
    f = check(Ks, sum(beta), 30)
    print(beta, "failures with r=0 allowed:", len(f), f[:2])
