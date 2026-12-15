"""Independent re-derivation of the ANS-218 certificate (Theorem 2).
Integer polynomial arithmetic in h, with k = b+2+h, scaled by L = prod beta_j!.
Also an exact integer check of (WY) for 2 <= k <= b+5, and consistency of the
polynomials with the integer values at k = b+2, b+3, b+4."""
import sys, json, time
from math import factorial
from ref import kernel, partitions

def padd(p, q, s=1):
    n = max(len(p), len(q)); r = [0] * n
    for i, c in enumerate(p): r[i] += c
    for i, c in enumerate(q): r[i] += s * c
    while r and r[-1] == 0: r.pop()
    return r

def pmul(p, q):
    if not p or not q: return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r

def peval(p, x):
    return sum(c * x ** i for i, c in enumerate(p))

def certify(beta):
    beta = tuple(beta); b = sum(beta)
    K, rows = kernel(beta)
    L = 1
    for x in beta: L *= factorial(x)
    cells = list(rows)
    # LQ[(i, c)] = L * Q_i(c + h) as integer poly in h
    lin_cache = {}
    def rising(c, d):  # prod_{t<d} (h + c + t)
        key = (c, d)
        if key not in lin_cache:
            p = [1]
            for t in range(d): p = pmul(p, [c + t, 1])
            lin_cache[key] = p
        return lin_cache[key]
    LQ = {}
    def Q(i, c):
        if i < 0 or i > b: return []
        if (i, c) not in LQ:
            tot = []
            for a in cells:
                w = rows[a][i]
                if not w: continue
                p = [w]
                for bj, aj in zip(beta, a):
                    d = bj - aj
                    p = pmul(p, [factorial(bj) // factorial(d) * x for x in rising(c, d)])
                tot = padd(tot, p)
            LQ[(i, c)] = tot
        return LQ[(i, c)]
    offs = range(-1, b + 2)
    groups = {}
    for oi in offs:
        for oj in offs:
            if oi < oj: continue
            ci, cj = b + 2 - oi, b + 2 - oj  # r = ci + h, s = cj + h
            if oi == oj:
                C = padd(pmul(Q(oi, ci), Q(oi, ci)), pmul(Q(oi - 1, ci), Q(oi + 1, ci)), -1)
            else:
                C = padd(pmul([2], pmul(Q(oi, ci), Q(oj, cj))),
                         padd(pmul(Q(oi - 1, ci), Q(oj + 1, cj)), pmul(Q(oj - 1, cj), Q(oi + 1, ci))), -1)
            groups.setdefault(oi + oj, []).append((oi, oj, C))
    npoly = 0; neg = []; prefixes = []
    for S, lst in groups.items():
        lst.sort(key=lambda t: t[0])
        tot = []
        for oi, oj, C in lst:
            tot = padd(tot, C)
            prefixes.append((S, oi, tot))
            if tot:
                npoly += 1
                if any(c < 0 for c in tot):
                    neg.append((S, oi))
    # exact integer check of WY for small k, and consistency for k=b+2..b+4
    def Cint(k, r, s):
        if r == s: return K(k, r) ** 2 - K(k - 1, r) * K(k + 1, r)
        return 2 * K(k, r) * K(k, s) - K(k - 1, r) * K(k + 1, s) - K(k - 1, s) * K(k + 1, r)
    intfail = []; mismatch = 0
    for k in range(2, b + 6):
        part = {}
        for m in range(2, 2 * k + 3):
            tot = 0
            for r in range(m // 2, 0, -1):
                s = m - r
                tot += Cint(k, r, s)
                if tot < 0: intfail.append((k, m, r))
                part[(m, r)] = tot
        if b + 2 <= k <= b + 4:
            h = k - b - 2
            for S, oi, P in prefixes:
                m = 2 * k - S; r = k - oi
                if r < 1 or m < 2: continue
                if peval(P, h) != L * L * part.get((m, r), 0): mismatch += 1
    return {"beta": list(beta), "npoly": npoly, "neg_prefixes": len(neg), "int_fail": len(intfail),
            "poly_int_mismatch": mismatch}

if __name__ == "__main__":
    mode = sys.argv[1]; out = open(sys.argv[2], "w")
    if mode == "mass":
        betas = [p for n in range(int(sys.argv[3]), int(sys.argv[4]) + 1) for p in partitions(n)]
    else:
        betas = [(a,) for a in range(int(sys.argv[3]), int(sys.argv[4]) + 1)]
    for beta in betas:
        t = time.time(); res = certify(beta); res["sec"] = round(time.time() - t, 2)
        out.write(json.dumps(res) + "\n"); out.flush()
