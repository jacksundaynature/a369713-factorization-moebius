"""For every x in S_{a,3} and every pair of covers u,v of x: the minimal common upper bounds of u,v.
Report the maximal rank distance rk(m) - rk(x) over minimal common upper bounds m (other than the forced top)."""
import sys, smodel
from rao import build
from collections import Counter
a = int(sys.argv[1])
E, rk, up, cov = build(a)
dist = Counter()
worst = None
for x in E:
    cs = cov[x]
    for i in range(len(cs)):
        for j in range(i+1, len(cs)):
            u, v = cs[i], cs[j]
            common = up[u] & up[v]
            mins = [m for m in common if not any(m in up[t] for t in common)]
            for m in mins:
                d = rk[m] - rk[x]
                slack = a - sum(r for r, c in m[0]) - 2*m[1]
                dist[(d, m == smodel.U(a))] += 1
                if (worst is None or d > worst[0]) and m != smodel.U(a): worst = (d, smodel.name(x), smodel.name(u), smodel.name(v), smodel.name(m))
print('a', a, sorted(dist.items()), 'worst non-top:', worst)
