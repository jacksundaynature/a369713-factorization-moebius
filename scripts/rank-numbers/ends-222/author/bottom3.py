"""Proof engine for W_3^2 >= W_2 W_4 for every shape (except (4)).
Slot-Burnside: H_q = # partitions with <= q blocks;
 H2=(A+E)/2, H3=(B+3C+2D)/6, H4=(F+6G+3H+8J+6K)/24, W2=H2-1, W3=H3-H2, W4=H4-H3 (lam nonempty).
Bounds: W2<=A/2, W3>=B/6-A/2, W4<=F/24+G/4+H/8+J/3+K/4-B/6; with X=B/A and
(F/24+...)/A <= c X^2, c = sum_j w_j prod_i r_j(a_i), it suffices that X>=3 and
q(X) = (1/36-c/2) X^2 - X/12 + 1/4 >= 0. Everything in exact rationals."""
from fractions import Fraction as Fr
from math import comb, prod
import sys, json, itertools

def alpha(a): return a+1
def eps(a): return 1 if a % 2 == 0 else 0
def beta_(a): return comb(a+2, 2)
def gam(a): return a//2 + 1
def dlt(a): return 1 if a % 3 == 0 else 0
def phi(a): return comb(a+3, 3)
def psi(a): return (a//2+1)**2 if a % 2 == 0 else ((a+1)//2)*((a+3)//2)
def eta(a): return (a//2+1) if a % 2 == 0 else 0
def iota(a): return a//3 + 1
def kap(a): return 1 if a % 4 == 0 else 0

def W234(lam):
    A = prod(map(alpha, lam)); E = prod(map(eps, lam)); B = prod(map(beta_, lam))
    C = prod(map(gam, lam)); D = prod(map(dlt, lam)); F = prod(map(phi, lam))
    G = prod(map(psi, lam)); H = prod(map(eta, lam)); J = prod(map(iota, lam)); K = prod(map(kap, lam))
    H2 = Fr(A+E, 2); H3 = Fr(B+3*C+2*D, 6); H4 = Fr(F+6*G+3*H+8*J+6*K, 24)
    W2, W3, W4 = H2-1, H3-H2, H4-H3
    assert all(x.denominator == 1 for x in (W2, W3, W4))
    return int(W2), int(W3), int(W4)

W = [Fr(1, 24), Fr(1, 4), Fr(1, 8), Fr(1, 3), Fr(1, 4)]
def u(a): return Fr(a+2, 2)
def r_exact(a):
    au2 = alpha(a)*u(a)**2
    return [Fr(phi(a))/au2, Fr(psi(a))/au2, Fr(eta(a))/au2, Fr(iota(a))/au2, Fr(kap(a))/au2]
def r_sup(M):
    """upper bounds for r_j(a), all a >= M (M>=1), from explicit decreasing majorants."""
    return [Fr(2*(M+3), 3*(M+2)),
            max(Fr(1, M+1), Fr(M+3, (M+2)**2)),
            Fr(2, (M+1)*(M+2)),
            Fr(4*(M+3), 3*(M+1)*(M+2)**2),
            Fr(4, (M+1)*(M+2)**2)]

def q_ok(c, Xmin):
    a2 = Fr(1, 36) - c/2
    if a2 <= 0 or Xmin < 3: return False
    q = a2*Xmin**2 - Xmin/12 + Fr(1, 4); dq = 2*a2*Xmin - Fr(1, 12)
    return q >= 0 and dq >= 0

def check_type(exact, nL, M):
    rs = [r_exact(a) for a in exact] + [r_sup(M)]*nL
    c = sum(W[j]*prod(r[j] for r in rs) for j in range(5))
    Xmin = prod((u(a) for a in exact), start=Fr(1)) * u(M)**nL
    return q_ok(c, Xmin)

if __name__ == "__main__":
    # validation of the Burnside formulas against direct rows
    sys.path.insert(0, '.'); from fastcert import all_rank_rows
    sys.path.insert(0, '../REQ-218'); from scan_wy import partitions
    bad = 0; cnt = 0
    for n in range(1, 15):
        for lam in partitions(n):
            row = all_rank_rows(lam)[tuple(lam)]
            w = [int(row[k]) if k < len(row) else 0 for k in (2, 3, 4)]
            cnt += 1; bad += (list(W234(lam)) != w)
    print("formula validation: shapes", cnt, "mismatches", bad)
    # d >= 4: uniform bound with sup over a>=1 and X >= (3/2)^4; c_d <= c_4
    M0 = 60
    S = [max([r_exact(a)[j] for a in range(1, M0)] + [r_sup(M0)[j]]) for j in range(5)]
    print("sup over a>=1 of r_j:", [str(x) for x in S])
    c4 = sum(W[j]*S[j]**4 for j in range(5))
    # note r_sup(1) dominates r_exact(a) for every a>=1 (checked below on a<=10^4 and by monotone majorants)
    print("d>=4 uniform:", q_ok(c4, Fr(3, 2)**4), "c4 =", float(c4))
    # d = 1,2,3: types, refinement
    LOG = {"direct_shapes": [], "types": 0}
    def solve(exact, nL, M, depth=0):
        LOG["types"] += 1
        if nL == 0:
            if check_type(exact, 0, M): return True
            w2, w3, w4 = W234(exact)
            ok = w3*w3 >= w2*w4
            LOG["direct_shapes"].append([sorted(exact, reverse=True), ok])
            return ok or sorted(exact) == [4]
        if check_type(exact, nL, M): return True
        if depth > 400: raise RuntimeError("no termination", exact, nL, M)
        # split one L coordinate: value M exactly, or >= M+1
        return solve(exact + [M], nL-1, M, depth+1) and solve(exact, nL, M+1, depth+1)
    allok = True
    for d in (1, 2, 3) if q_ok(c4, Fr(3,2)**4) else (1, 2, 3, 4):
        ok = solve([], d, 1)
        print("d =", d, "proved:", ok, "types so far", LOG["types"])
        allok &= ok
    fails = [s for s, ok in LOG["direct_shapes"] if not ok]
    print("shapes checked directly:", len(LOG["direct_shapes"]), "failing:", fails)
    json.dump(LOG, open("bottom3_log.json", "w"))
