import json, re
from fractions import Fraction
from Echeck import E_B
mine = {}
for f in ["M_all.jsonl", "M_clean.jsonl"]:
    for l in open(f):
        r = json.loads(l); mine[tuple(r["lam"])] = r["M"]
rows = []
for l in open("../REQ-233/table.md"):
    if not l.startswith("|") or "---" in l or "λ" in l: continue
    c = [x.strip() for x in l.strip().strip("|").split("|")]
    n, lam, M, E, D, ratio, sg = c
    lam = tuple(int(x) for x in lam.split(","))
    rows.append((int(n), lam, int(M), int(E), int(D), ratio, sg))
print("table rows:", len(rows))
bad = 0; cmpM = 0
for n, lam, M, E, D, ratio, sg in rows:
    e = E_B(lam)
    if e != E: print("E MISMATCH", lam, E, e); bad += 1
    if D != M - E: print("D MISMATCH", lam); bad += 1
    if abs(float(ratio) - M / E) > 1e-4: print("ratio MISMATCH", lam, ratio, M / E); bad += 1
    exp_ok = (M > 0) == ((n - 1) % 2 == 0)
    if (sg == "ok") != exp_ok: print("sign col MISMATCH", lam, sg, M); bad += 1
    if M == 0: print("ZERO", lam)
    if sum(lam) != n: print("n MISMATCH", lam)
    if lam in mine:
        cmpM += 1
        if mine[lam] != M: print("M MISMATCH", lam, M, mine[lam]); bad += 1
print("compared M:", cmpM, "bad:", bad)
# shapes in mine (all parts>=2, >=2 colours) missing from table
tl = {r[1] for r in rows}
miss = [l for l in mine if min(l) >= 2 and len(l) >= 2 and l not in tl]
print("missing from table:", miss)
# count per mass in table
from collections import Counter
print(sorted(Counter(r[0] for r in rows).items()))
viol = [r[1] for r in rows if r[6] != "ok"]
print("sign violations:", viol)
# P4
import collections
mx = collections.defaultdict(float)
for n, lam, M, E, *_ in rows:
    k = len(lam); mx[(k, n)] = max(mx[(k, n)], abs(M / E - 1))
for k in sorted({k for k, _ in mx}):
    print(k, [(n, round(mx[(k, n)], 4)) for (kk, n) in sorted(mx) if kk == k])
