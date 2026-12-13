"""Check the bound rk(c)-rk(x) <= max(3, spread(x)+2) for minimal Lemma-U candidates c of atom pairs of x
(c != top); report max of d - spread per (x shape, flag)."""
import sys, itertools, collections, smodel, local
from rao import build
a = int(sys.argv[1])
E, rk, up, cov = build(a)
top = max(E, key=lambda e: rk[e])
worst = collections.defaultdict(lambda: -99); viol = 0; n = 0
for x in E:
    if rk[top] - rk[x] < 3: continue
    S = local.slots_of(x); rs = [r for r, c in S]; sp = max(rs) - min(rs)
    mv = local.moves(local.base_rel(x), S, a)
    for (du, ru, u), (dv, rv, v) in itertools.combinations(mv, 2):
        cand = set(local.candidates(u, v, a).values())
        for c in cand:
            if c == top or any(d != c and c in up[d] for d in cand): continue
            d = rk[c] - rk[x]; n += 1
            worst[(len(S), x[1])] = max(worst[(len(S), x[1])], d - sp)
            if d > max(3, sp + 2): viol += 1; print('viol', smodel.name(x), smodel.name(u), smodel.name(v), smodel.name(c), d, sp)
print('a', a, 'minimal non-top candidates', n, 'violations of d <= max(3, spread+2):', viol, 'max d-spread by (blocks,flag):', dict(worst))
