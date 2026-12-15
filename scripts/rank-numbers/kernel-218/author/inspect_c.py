import sys, ast, sympy as sp
from symb import Qpolys, k
beta = ast.literal_eval(sys.argv[1]); b = sum(beta)
Q, r = Qpolys(beta)
def Kp(off_row, i):  # K(k+off_row, k-i)
    d = off_row + i
    if d < 0 or d > b: return 0
    return Q[d].subs(r, k - i)
offs = range(-1, b+2)
C = {}
for i in offs:
    for j in offs:
        if i < j: continue
        B = lambda p, q: Kp(0, p)*Kp(0, q) - Kp(-1, p)*Kp(1, q)
        C[(i,j)] = sp.expand(B(i,j) if i == j else B(i,j)+B(j,i))
for s in sorted(set(i+j for i,j in C)):
    row = [(i,j) for (i,j) in C if i+j == s]; row.sort()
    out = []
    for (i,j) in row:
        c = C[(i,j)]
        if c == 0: out.append("0"); continue
        P = sp.Poly(c, k); out.append(f"({i},{j}):deg{P.degree()} lc{P.LC()}")
    print(s, " | ".join(out))
