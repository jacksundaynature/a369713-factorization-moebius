"""Check the binomial-basis polynomials D_m (m=1,2,3) against direct rank rows."""
import json, sys
from math import comb
from fastcert import all_rank_rows
sys.path.insert(0, '../REQ-218'); from scan_wy import partitions
Ds = {m: {tuple(eval(k)): v for k, v in json.load(open(f"D_m{m}.json")).items()} for m in (1, 2, 3)}
def ev(P, e):
    t = 0
    for c, x in P.items():
        p = x
        for v in range(len(e)):
            p *= comb(e[v], c[v])
            if not p: break
        t += p
    return t
N = int(sys.argv[1]); cnt = bad = 0
for n in range(1, N+1):
    for lam in partitions(n):
        row = list(all_rank_rows(lam)[tuple(lam)])
        W = lambda k: int(row[k]) if 0 <= k < len(row) else 0
        for m in (1, 2, 3):
            T = 2*m+2; e = [0]*T
            for x in lam: e[min(x, T)-1] += 1
            direct = W(n-m)**2 - W(n-m-1)*W(n-m+1)
            cnt += 1
            if ev(Ds[m], e) != direct: bad += 1; print("MISMATCH", lam, m)
print("checked", cnt, "mismatches", bad)
