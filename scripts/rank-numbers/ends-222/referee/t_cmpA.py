import json, itertools
from topA import run
from ref import kernel, dp_rows, stirling2
def row(lam):
    beta = tuple(x for x in lam if x > 1); j = sum(1 for x in lam if x == 1); n = sum(lam)
    if not beta: return [stirling2(n, k) for k in range(n + 1)]
    if j == 0: return dp_rows(beta)[beta]
    K, _ = kernel(beta); return [sum(stirling2(j, r) * K(k, r) for r in range(1, j + 1)) for k in range(n + 1)]
for m in (2, 3):
    T, pts, Wv, Mc = run(m)
    d = json.load(open('../REQ-222/D_m%d.json' % m))
    mine = {str(c): v for c, v in Mc.items()}
    diff = sum(1 for k in set(d) | set(mine) if d.get(k, 0) != mine.get(k, 0))
    # validate values against direct rows, |e| <= 5, mass <= 15
    bad = n = 0
    for e in pts:
        if sum(e) == 0 or sum(e) > 5: continue
        lam = tuple(sorted([v + 1 for v in range(T) for _ in range(e[v])], reverse=True))
        if sum(lam) > 15: continue
        r = row(lam); N = sum(lam)
        for j in (m - 1, m, m + 1):
            want = r[N - j] if 0 <= N - j < len(r) else 0
            n += 1; bad += Wv[j].get(e, 0) != want
    print("m", m, "coefficient differences vs author:", diff, "| W value checks", n, "bad", bad, flush=True)
