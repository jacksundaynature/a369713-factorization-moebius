from fractions import Fraction as F
from poset import build
import sys
def zeta_coeffs(lam):
    bot, top, elems, up = build(lam)
    asc = sorted(elems, key=lambda t: -len(t))
    down = {x: [] for x in elems}
    for x in elems:
        for y in up[x]: down[y].append(x)
    R = len(bot)-1
    v = {x: (1 if x == bot else 0) for x in elems}; vals = []
    for m in range(1, R+2):
        v = {y: sum(v[z] for z in down[y]) for y in asc}; vals.append((m, v[top]))
    # also Z(0)=0 known (bounded, bot!=top). Solve Vandermonde for coefficients with points m=0..R
    pts = [(0, 0)] + vals[:R]
    n = len(pts)
    A = [[F(x)**p for p in range(n)] + [F(y)] for x, y in pts]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[piv] = A[piv], A[c]
        A[c] = [a/A[c][c] for a in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [a - A[r][c]*b for a, b in zip(A[r], A[c])]
    co = [A[i][-1] for i in range(n)]
    # check extra point
    x, y = vals[R]
    assert sum(c*x**i for i, c in enumerate(co)) == y
    return co
for n in range(2, int(sys.argv[1])+1):
    co = zeta_coeffs((n,))
    print(n, ''.join('0' if c == 0 else ('+' if c > 0 else '-') for c in co), 'Z(-1)=', sum(c*(-1)**i for i, c in enumerate(co)), flush=True)

def sturm_real_roots(co):
    # number of distinct real roots of polynomial (coeffs low->high), via Sturm
    def trim(p):
        while p and p[-1] == 0: p = p[:-1]
        return p
    def deriv(p): return [i*p[i] for i in range(1, len(p))]
    def rem(a, b):
        a = a[:]
        while len(a) >= len(b) and a:
            q = a[-1]/b[-1]; s = len(a)-len(b)
            for i in range(len(b)): a[i+s] -= q*b[i]
            a = trim(a)
        return a
    seq = [trim(co), trim(deriv(co))]
    while True:
        r = rem(seq[-2], seq[-1])
        if not r: break
        seq.append([-c for c in r])
    def changes(sgns):
        s = [x for x in sgns if x != 0]
        return sum(1 for a, b in zip(s, s[1:]) if a*b < 0)
    lead = lambda p: p[-1]
    at_pinf = [1 if lead(p) > 0 else -1 for p in seq]
    at_minf = [(1 if lead(p) > 0 else -1)*(-1)**(len(p)-1) for p in seq]
    return changes(at_minf) - changes(at_pinf)
