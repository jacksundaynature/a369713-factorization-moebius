import json
from math import factorial, comb
from mob import M
mine = {}
for f in ["M_all.jsonl", "M_clean.jsonl"]:
    for l in open(f):
        r = json.loads(l); mine[tuple(r["lam"])] = r["M"]
def get(lam):
    lam = tuple(sorted(lam, reverse=True))
    if lam not in mine: mine[lam] = M(lam)
    return mine[lam]
# P1
for m in range(1, 5):
    pred = factorial(2*m+2)//(6*2**m) + (-1)**m*factorial(m)*comb(m,2)//2
    v = get((3,)+(2,)*m); print("P1 m=%d mine=%d pred=%d %s" % (m, v, pred, v == pred))
# P2 series
num = [-1,4,-1,-11,11,-3,0,10,-13,7,-7,7,-1]
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
den = [1]
for f in [[1,1]]*3 + [[1,-1]] + [[1,0,-1,0,-1]]*3: den = pmul(den, f)
N = 12; ser = []
for k in range(N):
    s = (num[k] if k < len(num) else 0) - sum(den[j]*ser[k-j] for j in range(1, min(k, len(den)-1)+1))
    ser.append(s)  # den[0]=1
for a in range(0, 9):
    v = get((2,2,a) if a else (2,2))
    print("P2 a=%d mine=%d series=%d %s" % (a, v, ser[a], v == ser[a]))
# compare with author's rows file
rows = {}
for l in open("../REQ-233/rows_2,2.jsonl"):
    r = json.loads(l); rows.setdefault(str(r)[:0], None)
print(open("../REQ-233/rows_2,2.jsonl").readline()[:200])
