"""Which excluded hypotheses of Proposition C are actually needed (classification of failures)."""
import sys
from eng import *
from chk_C import E_terms, doubled
lam = eval(sys.argv[1]); xs = doubled(lam); st = {}
for v in all_partitions(lam):
    elems, covers = down_set(v); mu = mobius_to_top(elems, covers, v)
    for W in elems:
        for x in xs:
            if W.count(x) != 2: continue
            r = len(W)-len(v); nsing = v.count(x); x2 = tuple(2*t for t in x) in v
            att, cro = E_terms(W, x)
            ok = (-sum(mu.get(a,0) for a in att)-sum(mu.get(c,0) for c in cro)) == mu[W]
            key = ('r<3' if r < 3 else 'r>=3', 'sing%d' % nsing, 'x2' if x2 else '-')
            a = st.setdefault(key, [0, 0]); a[0] += 1; a[1] += (not ok)
for k in sorted(st): print(lam, k, 'n=%d fail=%d' % tuple(st[k]))
