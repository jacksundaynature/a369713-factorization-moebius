"""Symbolic certification (in k) of the centre-outward partial-sum criterion.
For k >= b+2 the window r in [k-b-1, k+1] avoids r<1, and every K(k', r) is a
polynomial in k. We build all partial sums as integer polynomials in k and certify
nonnegativity for k>=k0 by finding a shift k = k0 + h with all coefficients >= 0;
smaller k are checked exactly with integers."""
import sys, ast, time
import sympy as sp
from math import comb
from core import sub_vectors, W, kernel_poly_coeffs
from wy import check

k = sp.Symbol('k'); h = sp.Symbol('h')

def Qpolys(beta):
    r = sp.Symbol('r')
    b = sum(beta); subs = sub_vectors(beta)
    Q = {}
    for i in range(b+1):
        expr = 0
        for a in subs:
            w = W(a, i)
            if w == 0: continue
            p = 1
            for bj, aj in zip(beta, a):
                d = bj - aj
                p *= sp.binomial(r + d - 1, d).expand(func=True) if d > 0 else 1
            expr += w * p
        Q[i] = sp.expand(sp.expand_func(expr))
    return Q, r

def certify(beta, verbose=False):
    b = sum(beta)
    Q, r = Qpolys(beta)
    def Kp(kk, rr):  # kk, rr are sympy exprs, offset i = kk-rr must be integer constant
        i = sp.simplify(kk - rr)
        i = int(i)
        if i < 0 or i > b: return sp.Integer(0)
        return Q[i].subs(r, rr)
    # offsets: r = k - i, i in [-1, b+1]
    offs = list(range(-1, b+2))
    C = {}
    for i in offs:
        for j in offs:
            rr, ss = k - i, k - j
            if not (i >= j):  # r <= s  <=> i >= j
                continue
            B1 = Kp(k, rr)*Kp(k, ss) - Kp(k-1, rr)*Kp(k+1, ss)
            if i == j:
                C[(i, j)] = sp.expand(B1)
            else:
                C[(i, j)] = sp.expand(B1 + Kp(k, ss)*Kp(k, rr) - Kp(k-1, ss)*Kp(k+1, rr))
    # group by m = r+s = 2k - (i+j); centre first means r largest => i smallest (with i>=j)
    groups = {}
    for (i, j), c in C.items():
        groups.setdefault(i+j, []).append((i, j, c))
    k0_needed = b + 2
    polys = []
    for sgn, lst in groups.items():
        lst.sort(key=lambda t: t[0])  # i ascending => r descending (centre first)
        tot = 0
        for (i, j, c) in lst:
            tot = sp.expand(tot + c)
            if tot != 0:
                polys.append(((i, j), tot))
    # certify each polynomial nonneg for k >= K0
    worst = b + 2
    for key, P in polys:
        Pp = sp.Poly(P, k)
        if Pp.LC() < 0:
            return None, ("negative leading coeff", key, P)
        k0 = b + 2
        while True:
            sh = sp.Poly(Pp.as_expr().subs(k, k0 + h), h)
            if all(c >= 0 for c in sh.all_coeffs()):
                break
            k0 += 1
            if k0 > 10**4:
                return None, ("no shift found", key, P)
        worst = max(worst, k0)
    # exact integer check for 2 <= k < worst (and boundary region)
    K = kernel_poly_coeffs(beta)
    f = check(K, b, worst + 2)
    if f:
        return None, ("finite failure", f[:3])
    return worst, len(polys)

if __name__ == "__main__":
    beta = ast.literal_eval(sys.argv[1])
    t = time.time()
    print(beta, certify(beta), round(time.time()-t, 2))
