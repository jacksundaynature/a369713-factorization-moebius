"""Far common upper bounds: for each state x, ordered atom pair (u,v), the minimal elements among the
Lemma-U candidates; group those at rank distance >= 4 from x by (shape of x, move kinds of u and v,
target shape), and fit distance = (spread of the slots involved) + const."""
import sys, itertools, collections, smodel, local
from rao import build
a = int(sys.argv[1])
E, rk, up, cov = build(a)
top = max(E, key=lambda e: rk[e])
groups = collections.defaultdict(list)
hist = collections.Counter()
for x in E:
    if rk[top] - rk[x] < 3: continue
    S = local.slots_of(x)
    mv = local.moves(local.base_rel(x), S, a)
    for (du, ru, u), (dv, rv, v) in itertools.combinations(mv, 2):
        cand = set(local.candidates(u, v, a).values())
        mins = [c for c in cand if not any(d != c and d in cand and c in up[d] for d in cand)]
        for c in mins:
            d = rk[c] - rk[x]
            hist[(d, c == top)] += 1
            if d >= 4 and c != top:
                kind = (len(S), x[1], du[0], dv[0], len(c[0]))
                rs = [r for r, cc in S]
                groups[kind].append((d, max(rs) - min(rs), smodel.name(x), smodel.name(u), smodel.name(v), smodel.name(c)))
print('a', a, 'distance histogram (dist, is_top): count')
for k in sorted(hist): print('  ', k, hist[k])
print('far (>=4, non-top) groups: (x blocks, x flag, move u, move v, target blocks) -> n, max dist, d - spread range, example')
for k in sorted(groups):
    L = groups[k]
    diffs = sorted(set(d - sp for d, sp, *_ in L))
    ex = max(L)
    print('  ', k, len(L), max(d for d, *_ in L), diffs, ex[2:])
