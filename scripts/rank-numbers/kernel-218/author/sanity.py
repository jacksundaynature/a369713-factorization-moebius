import sympy as sp
from symb import Qpolys
from core import kernel_poly_coeffs
for beta in [(3,),(2,1),(3,2,1),(4,4)]:
    Q, r = Qpolys(beta); K = kernel_poly_coeffs(beta)
    bad = 0
    for rr in range(1, 30):
        for i in Q:
            if Q[i].subs(r, rr) != K(rr+i, rr): bad += 1
    print(beta, "mismatches", bad)
