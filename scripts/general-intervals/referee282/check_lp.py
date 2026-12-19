#!/usr/bin/env python3
"""Re-run enum4.py for one N with every LP decision cross-checked by Fourier-Motzkin.

Usage: python3 check_lp.py N OUTFILE
"""
import sys
from fractions import Fraction
from math import gcd
import enum4

def prim(v):
    g = 0
    for a in v:
        g = gcd(g, a)
    return tuple(a // g for a in v) if g else tuple(v)

def fm_feasible(rows, d):
    """Strict homogeneous system: exists x with A x = 0, 0 < x_1 < ... < x_d ?"""
    S = enum4.Space()
    for r in rows:
        S.add(list(r))
    K = S.kernel_basis(d)  # x = sum lam_i K_i
    k = len(K)
    if k == 0:
        return False
    cons = set()
    def lin(coeffs):  # coefficients of lam for linear form on x
        return prim([sum(c * K[i][j] for j, c in enumerate(coeffs)) for i in range(k)])
    e = [0] * d; e[0] = 1
    cons.add(lin(e))
    for j in range(d - 1):
        e = [0] * d; e[j] = -1; e[j + 1] = 1
        cons.add(lin(e))
    for var in range(k):
        pos = [c for c in cons if c[var] > 0]
        neg = [c for c in cons if c[var] < 0]
        zer = [c for c in cons if c[var] == 0]
        new = set(zer)
        for p in pos:
            for q in neg:
                new.add(prim([p[t] * (-q[var]) + q[t] * p[var] for t in range(k)]))
        cons = new
        if any(all(a == 0 for a in c) for c in cons):
            return False
    return not any(True for c in cons)  # all remaining are 0>0 only if nonempty

counter = {"calls": 0, "feas": 0, "infeas": 0}
_orig = enum4.lp_feasible
def checked(rows, d):
    r = _orig(rows, d)
    f = fm_feasible(rows, d)
    counter["calls"] += 1
    counter["feas" if f else "infeas"] += 1
    if (r is not None) != f:
        raise AssertionError(("LP mismatch", rows, d, r, f))
    return r
enum4.lp_feasible = checked

if __name__ == "__main__":
    enum4.main()
    print("LPCHECK", counter)
