"""Analyse w_k(lambda) for all shapes up to a mass, from fast.py output + simple-colour law.
Usage: python3 analyze.py MAXMASS file1.jsonl file2.jsonl ...
Writes table_all.jsonl (shape, w) and prints summaries.
"""
import sys, json
from fractions import Fraction
from law import load, closure, P_to_w
from brute import partitions_int


def chi_from_w(w):  # coefficients of chi, highest degree first: chi = sum w_k t^{n-1-k}
    return list(w)


def poly_eval(c, x):  # c highest first
    v = 0
    for a in c:
        v = v * x + a
    return v


def deriv(c):
    n = len(c) - 1
    return [a * (n - i) for i, a in enumerate(c[:-1])]


def polyrem(a, b):
    a = [Fraction(x) for x in a]
    b = [Fraction(x) for x in b]
    while len(a) >= len(b) and any(a):
        if a[0] == 0:
            a.pop(0)
            continue
        q = a[0] / b[0]
        for i in range(len(b)):
            a[i] -= q * b[i]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def sturm_real_roots(c):
    """number of distinct real roots of polynomial c (highest first)"""
    while c and c[0] == 0:
        c = c[1:]
    if len(c) <= 1:
        return 0
    seq = [[Fraction(x) for x in c], [Fraction(x) for x in deriv(c)]]
    while True:
        r = polyrem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-x for x in r])

    def signs_at_inf(sgn):
        out = []
        for p in seq:
            deg = len(p) - 1
            s = (1 if p[0] > 0 else -1) * (sgn ** deg)
            out.append(s)
        ch = 0
        for a, b in zip(out, out[1:]):
            if a != b:
                ch += 1
        return ch
    return signs_at_inf(-1) - signs_at_inf(1)


def squarefree_part_degree(c):
    # degree of gcd(c, c') -> number of repeated roots
    a = [Fraction(x) for x in c]
    b = [Fraction(x) for x in deriv(c)]
    while b:
        a, b = b, polyrem(a, b)
    return len(a) - 1


def real_rooted(c):
    """all roots real (with multiplicity)?"""
    while c and c[0] == 0:
        c = c[1:]
    n = len(c) - 1
    if n <= 0:
        return True
    # count real roots with multiplicity: distinct real roots of c and of the gcd chain
    total = 0
    p = c
    while len(p) > 1:
        total += sturm_real_roots(p)
        a = [Fraction(x) for x in p]
        b = [Fraction(x) for x in deriv(p)]
        while b:
            a, b = b, polyrem(a, b)
        g = a
        if len(g) == 1:
            break
        # p <- gcd(p,p') normalised to integers not needed for Sturm
        p = [x / g[0] for x in g]
    return total == n


def main():
    M = int(sys.argv[1])
    D = load(sys.argv[2:])
    D = closure(D, M)
    rows = []
    for n in range(1, M + 1):
        for lam in partitions_int(n):
            w = P_to_w(D[lam])
            rows.append((lam, w))
    with open("table_all_%d.jsonl" % M, "w") as f:
        for lam, w in rows:
            f.write(json.dumps({"shape": lam, "w": w}) + "\n")
    q1fail, lcfail_s, lcfail_abs, unifail, nonreal = [], [], [], [], []
    for lam, w in rows:
        s = [(-1) ** k * x for k, x in enumerate(w)]
        bad = [k for k, x in enumerate(s) if x < 0]
        if bad:
            q1fail.append((lam, bad))
        a = [abs(x) for x in w]
        # trim trailing zeros (one-colour shapes)
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        st = list(s)
        while len(st) > 1 and st[-1] == 0:
            st.pop()
        lcb = [k for k in range(1, len(a) - 1) if a[k] ** 2 < a[k - 1] * a[k + 1]]
        if lcb:
            lcfail_abs.append((lam, lcb))
        lcs = [k for k in range(1, len(st) - 1) if st[k] ** 2 < st[k - 1] * st[k + 1]]
        if lcs:
            lcfail_s.append((lam, lcs))
        # unimodality of |w|
        k = 0
        while k + 1 < len(a) and a[k + 1] >= a[k]:
            k += 1
        while k + 1 < len(a) and a[k + 1] <= a[k]:
            k += 1
        if k + 1 < len(a):
            unifail.append(lam)
        if not real_rooted(w):
            nonreal.append(lam)
    print("shapes:", len(rows))
    print("Q1 failures:", len(q1fail))
    for x in q1fail:
        print("  ", x)
    print("LC failures of |w|:", len(lcfail_abs))
    for x in lcfail_abs[:60]:
        print("  ", x)
    print("LC failures of signed seq (-1)^k w_k:", len(lcfail_s))
    print("unimodality failures of |w|:", len(unifail), unifail[:40])
    print("real-rooted chi:", len(rows) - len(nonreal), "of", len(rows))
    rr = [lam for lam, w in rows if lam not in nonreal]
    print("  real-rooted shapes:", rr)


if __name__ == "__main__":
    main()
