"""Fast exact certificate of (WY) for K_beta, all k (integer arithmetic only).
Q_i(r) = sum_{alpha<=beta} W_i(alpha) prod_j C(beta_j-alpha_j+r-1, beta_j-alpha_j); scaled by
L = prod beta_j! to integer polynomials. Partial sums are integer polynomials in h = k-(b+2);
certificate: all coefficients >= 0, plus exact integer check of (WY) for 2 <= k <= b+4."""
import sys, json, time, itertools
from math import comb, factorial
import numpy as np

def all_rank_rows(beta):
    """dp[alpha] = rank row (t-polynomial) of every sub-vector alpha <= beta, int objects."""
    d = len(beta); n = sum(beta)
    shape = tuple(b+1 for b in beta) + (n+1,)
    dp = np.zeros(shape, dtype=object); dp[(0,)*d + (0,)] = 1
    for v in itertools.product(*[range(b+1) for b in beta]):
        if not any(v): continue
        j = next(i for i in range(d) if v[i] > 0)
        # forward recursion along coordinate j
        for a in range(v[j], beta[j]+1):
            tgt = [slice(None)]*d; src = [slice(None)]*d
            for i in range(d):
                if i == j:
                    tgt[i] = a; src[i] = a - v[j]
                else:
                    tgt[i] = slice(v[i], beta[i]+1); src[i] = slice(0, beta[i]+1-v[i])
            T = tuple(tgt) + (slice(1, None),); S = tuple(src) + (slice(0, -1),)
            dp[T] = dp[T] + dp[S]
    return dp

def rising_poly(d):
    """integer coefficients (in r) of r(r+1)...(r+d-1)."""
    p = [1]
    for s in range(d):
        q = [0]*(len(p)+1)
        for e, c in enumerate(p):
            q[e+1] += c; q[e] += s*c
        p = q
    return p

def pmul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out

def padd(a, b, s=1):
    n = max(len(a), len(b)); out = [0]*n
    for i, x in enumerate(a): out[i] += x
    for i, x in enumerate(b): out[i] += s*x
    return out

def taylor_shift(p, c):
    """p(r) -> p(h+c) coefficients in h."""
    out = [0]*len(p)
    for e, a in enumerate(p):
        if a:
            for t in range(e+1):
                out[t] += a*comb(e, t)*c**(e-t)
    return out

def certify(beta):
    beta = tuple(sorted(beta, reverse=True)); b = sum(beta); d = len(beta)
    L = 1
    for x in beta: L *= factorial(x)
    dp = all_rank_rows(beta)
    # Q_i as integer polys in r (times L)
    Q = [[0] for _ in range(b+1)]
    rp = {}
    for alpha in itertools.product(*[range(x+1) for x in beta]):
        row = dp[alpha]
        poly = [L]
        for bj, aj in zip(beta, alpha):
            dd = bj - aj
            if dd not in rp: rp[dd] = rising_poly(dd)
            poly = pmul(poly, rp[dd])
        poly = [c // 1 for c in poly]
        den = 1
        for bj, aj in zip(beta, alpha): den *= factorial(bj-aj)
        poly = [c // den for c in poly]   # exact: L*prod(1/d!) integer
        for i in range(b+1):
            w = int(row[i]) if i < len(row) else 0
            if w: Q[i] = padd(Q[i], [w*c for c in poly])
    # integer evaluation K(k,r) (times L)
    def Kval(k, r):
        i = k - r
        if r < 1 or i < 0 or i > b: return 0
        return sum(c * r**e for e, c in enumerate(Q[i]))
    # exact small-k check
    def wy_ok(k):
        rs = range(max(1, k-b-1), k+2)
        C = {}
        for r in rs:
            for s in rs:
                if r > s: continue
                v = Kval(k, r)*Kval(k, s) - Kval(k-1, r)*Kval(k+1, s)
                if r != s: v += Kval(k, s)*Kval(k, r) - Kval(k-1, s)*Kval(k+1, r)
                C[(r, s)] = v
        groups = {}
        for (r, s), v in C.items(): groups.setdefault(r+s, []).append((r, v))
        for m, lst in groups.items():
            tot = 0
            for r, v in sorted(lst, key=lambda t: -t[0]):
                tot += v
                if tot < 0: return False
        return True
    for k in range(2, b+5):
        if not wy_ok(k): return {"beta": beta, "ok": False, "where": "small k", "k": k}
    # symbolic part: K(k+e, k-o) = Q_{e+o}(h + b+2-o)
    shifted = {}
    def Kh(e, o):
        i = e + o
        if i < 0 or i > b: return None
        key = (i, o)
        if key not in shifted: shifted[key] = taylor_shift(Q[i], b+2-o)
        return shifted[key]
    offs = range(-1, b+2)
    C = {}
    for i in offs:
        for j in offs:
            if i < j: continue
            def B(p, q):
                A1, A2, A3, A4 = Kh(0, p), Kh(0, q), Kh(-1, p), Kh(1, q)
                out = [0]
                if A1 is not None and A2 is not None: out = padd(out, pmul(A1, A2))
                if A3 is not None and A4 is not None: out = padd(out, pmul(A3, A4), -1)
                return out
            v = B(i, j) if i == j else padd(B(i, j), B(j, i))
            C[(i, j)] = v
    groups = {}
    for (i, j), v in C.items(): groups.setdefault(i+j, []).append((i, v))
    npoly = 0
    for s, lst in groups.items():
        tot = [0]
        for i, v in sorted(lst, key=lambda t: t[0]):
            tot = padd(tot, v)
            if any(tot):
                npoly += 1
                if any(c < 0 for c in tot):
                    return {"beta": beta, "ok": False, "where": "poly", "offsets": i}
    return {"beta": beta, "ok": True, "npoly": npoly}

def partitions_noones(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for p in range(min(n, maxp), 1, -1):
        for rest in partitions_noones(n-p, p): yield (p,) + rest

if __name__ == "__main__":
    mode = sys.argv[1]; out = open(sys.argv[-1], "a"); t0 = time.time()
    if mode == "mass":
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        todo = [p for n in range(lo, hi+1) for p in partitions_noones(n)]
    elif mode == "one":
        lo, hi = int(sys.argv[2]), int(sys.argv[3]); todo = [(a,) for a in range(lo, hi+1)]
    elif mode == "list":
        todo = [tuple(x) for x in json.loads(sys.argv[2])]
    for beta in todo:
        t = time.time(); res = certify(beta); res["sec"] = round(time.time()-t, 2)
        out.write(json.dumps(res) + "\n"); out.flush()
        if not res["ok"]: print("FAIL", res, flush=True)
        if time.time() - t0 > 850: print("time cap after", beta, flush=True); break
    print("done", mode, round(time.time()-t0, 1), flush=True)
