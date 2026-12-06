#!/usr/bin/env python3
"""Independent referee check (written from the definitions in proofs/upper_bounds.md, not from Codex code).

1. mu(x,(k)) on P_k by the upper-column recursion.
2. Allowed unit bumps: defined by the packing condition  y u (2) not<=* y+e  (brute-force bin packing),
   compared with the consecutive-size rule.
3. W_k(nu,y): signed walks of allowed unit bumps, intermediates of mass <= k-2, endpoint mass <= k.
4. Assembly identity (Lemma 9.1) with M(y) computed from the A-trick survivors in P_k.
5. (W2) sums for R = 6 and R = 5.22; worst ratios against 14^d and 14151^d; (2.2) A_h <= x^d C_x^h.
"""
import sys
from functools import lru_cache
from fractions import Fraction
from collections import defaultdict

KMU = int(sys.argv[1]) if len(sys.argv) > 1 else 14     # assembly check up to this k
KW = int(sys.argv[2]) if len(sys.argv) > 2 else 20      # (W2) check up to this k


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def cores_upto(n):
    out = []
    for s in range(0, n + 1):
        for p in partitions(s):
            if all(q >= 2 for q in p):
                out.append(p)
    return out


def norm(t):
    return tuple(sorted(t, reverse=True))


# ---------- mu on P_k ----------
MU = {}
UP = {}


def build_mu(k):
    parts = list(partitions(k))
    up = {}
    for x in sorted(parts, key=len):
        s = {x}
        n = len(x)
        for i in range(n):
            for j in range(i + 1, n):
                y = norm(x[:i] + x[i + 1:j] + x[j + 1:] + (x[i] + x[j],))
                s |= up[y]
        up[x] = frozenset(s)
    mu = {}
    for x in sorted(parts, key=len):
        if len(x) == 1:
            mu[x] = 1
        else:
            mu[x] = -sum(mu[y] for y in up[x] if y != x)
    MU[k] = mu
    UP[k] = up


# ---------- packing ----------
@lru_cache(maxsize=None)
def packs(items, bins):
    """items, bins: sorted-desc tuples. True iff items can be packed into bins (content <= size)."""
    if not items:
        return True
    if sum(items) > sum(bins):
        return False
    it = items[0]
    rest = items[1:]
    seen = set()
    for b in range(len(bins)):
        if bins[b] >= it and bins[b] not in seen:
            seen.add(bins[b])
            nb = norm(bins[:b] + (bins[b] - it,) + bins[b + 1:])
            if packs(rest, nb):
                return True
    return False


def unit_bumps(y):
    """all multisets y+e, e in {0,1}^l \\ 0 ; returns list of (z, set of bumped values)"""
    vals = sorted(set(y))
    mult = {v: y.count(v) for v in vals}
    res = []

    def rec(i, cur):
        if i == len(vals):
            if any(cur):
                z = []
                for v, t in zip(vals, cur):
                    z += [v + 1] * t + [v] * (mult[v] - t)
                res.append((norm(z), frozenset(v for v, t in zip(vals, cur) if t)))
            return
        for t in range(mult[vals[i]] + 1):
            rec(i + 1, cur + [t])
    rec(0, [])
    return res


rule_mismatch = 0
rule_checked = 0


@lru_cache(maxsize=None)
def allowed_steps(y):
    global rule_mismatch, rule_checked
    out = []
    A = norm(y + (2,))
    for z, B in unit_bumps(y):
        pack_allowed = not packs(A, z)
        cons_allowed = not any((v + 1) in B for v in B)
        rule_checked += 1
        if pack_allowed != cons_allowed:
            rule_mismatch += 1
        if pack_allowed:
            out.append(z)
    return tuple(out)


def walk_sums(nu, k):
    """W_k(nu, y) for all y; and W_inf restricted to mass <= k."""
    W = defaultdict(int)
    Winf = defaultdict(int)
    W[nu] = 1
    Winf[nu] = 1
    # process states by mass
    frontier = {nu}
    bymass = defaultdict(set)
    bymass[sum(nu)].add(nu)
    for m in range(sum(nu), k + 1):
        for y in sorted(bymass[m]):
            for z in allowed_steps(y):
                if sum(z) > k:
                    continue
                bymass[sum(z)].add(z)
                Winf[z] -= Winf[y]
                if m <= k - 2:
                    W[z] -= W[y]
    return W, Winf


def assembly_check(k):
    mu = MU[k]
    up = UP[k]
    bad = 0
    tot = 0
    surv_rule_bad = 0
    # M(y) for nonterminal cores y
    Mval = {}
    for y in cores_upto(k - 2):
        if y == () and k == 2:
            continue
        x = norm(y + (1,) * (k - sum(y)))
        A = norm(y + (2,) + (1,) * (k - sum(y) - 2))
        top = (k,)
        surv = [z for z in up[x] if z != x and z != top and z not in up[A]]
        survcores = {tuple(q for q in z if q >= 2): z for z in surv}
        steps = set(allowed_steps(y))
        # every allowed unit bump of mass <= k must be a survivor; every non-allowed unit bump must not be
        for z, B in unit_bumps(y):
            if sum(z) > k:
                continue
            zz = norm(z + (1,) * (k - sum(z)))
            is_s = zz in surv
            if is_s != (z in steps) and zz != top:
                surv_rule_bad += 1
        Mv = 0
        for z in surv:
            c = tuple(q for q in z if q >= 2)
            if c in steps:
                continue
            Mv += mu[z]
        Mval[y] = Mv
    for nu in cores_upto(k):
        if nu == ():
            continue
        W, _ = walk_sums(nu, k)
        rhs = 0
        for y, w in W.items():
            if w == 0:
                continue
            if sum(y) <= k - 2:
                rhs -= w * Mval[y]
            else:
                rhs += w * mu[norm(y + (1,) * (k - sum(y)))]
        lhs = mu[norm(nu + (1,) * (k - sum(nu)))]
        tot += 1
        if lhs != rhs:
            bad += 1
            if bad <= 5:
                print("ASSEMBLY FAIL", k, nu, lhs, rhs)
    return tot, bad, surv_rule_bad


def main():
    print("== assembly identity (Lemma 9.1) and survivor rule ==")
    for k in range(3, KMU + 1):
        build_mu(k)
        tot, bad, sb = assembly_check(k)
        print(f"k={k}: cores {tot}, assembly failures {bad}, survivor-rule mismatches {sb}")
    print("== (W2) ==")
    x1, R1 = Fraction(3, 2), 6
    Cx1 = 1 + 1 / (x1 - 1) + x1 * x1
    worst = {}
    worst22 = (0, None)
    wA = (0, None)
    count = 0
    for k in range(2, KW + 1):
        for nu in cores_upto(k):
            if nu == ():
                continue
            d = len(set(nu))
            W, Winf = walk_sums(nu, k)
            for R, c in ((6.0, 14.0), (5.22, 14151.0), (2.5, 1.0)):
                s = sum(abs(w) * R ** (-(sum(y) - sum(nu))) for y, w in W.items())
                r = s / c ** d
                key = R
                if key not in worst or r > worst[key][0]:
                    worst[key] = (r, nu, k, s, s ** (1.0 / d))
                kk = ('root', R)
                if kk not in worst or s ** (1.0 / d) > worst[kk][0]:
                    worst[kk] = (s ** (1.0 / d), nu, k, s)
            # (2.2): A_h <= x^d C_x^h  (x = 3/2, C_x = 21/4)
            A = defaultdict(int)
            for y, w in Winf.items():
                A[sum(y) - sum(nu)] += abs(w)
            for h, a in A.items():
                r = a / (1.5 ** d * 5.25 ** h)
                if r > wA[0]:
                    wA = (r, nu, k, h, a)
            # (2.3) consistency: W_k = W_inf below mass k; correction at mass k
            for y, w in W.items():
                if sum(y) <= k - 1 and w != Winf[y]:
                    print("2.3 mismatch below k", nu, k, y)
            count += 1
    print("pairs (nu,k) tested:", count)
    for R in (6.0, 5.22, 2.5):
        r, nu, k, s, root = worst[R]
        print(f"R={R}: worst sum/c^d = {r:.3e} at nu={nu}, k={k}, sum={s:.4f}")
        r2 = worst[('root', R)]
        print(f"R={R}: max sum^(1/d) = {r2[0]:.4f} at nu={r2[1]}, k={r2[2]}, sum={r2[3]:.4f}")
    print(f"(2.2) worst A_h/(x^d C_x^h) = {wA[0]:.4f} at nu={wA[1]}, k={wA[2]}, h={wA[3]}, A_h={wA[4]}")
    print("allowed-rule checks:", rule_checked, "mismatches (packing vs consecutive):", rule_mismatch)


main()
