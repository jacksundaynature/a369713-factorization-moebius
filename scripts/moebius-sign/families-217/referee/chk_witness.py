"""(12,2) witness and the decomposition of identity (C)."""
from eng import *

W = [(1, 0)] * 6 + [(2, 0)] * 3 + [(0, 1), (0, 1)]
v = [(5, 1), (7, 1)]
m, elems, covers, mu = mu_interval(W, v)
print('size', len(elems), 'mu(W,v)', m, 'rank', len(W) - len(v))
x = (0, 1)
W0 = [(1, 0)] * 6 + [(2, 0)] * 3
att = {}
for b in set(W0):
    r = list(W0)
    r.remove(b)
    a = canon(r + [add(b, x), x])
    att[a] = b
cro = {}
for i in range(len(W0)):
    for j in range(i + 1, len(W0)):
        r = [W0[k] for k in range(len(W0)) if k not in (i, j)]
        c = canon(r + [add(W0[i], x), add(W0[j], x)])
        cro[c] = (W0[i], W0[j])
SA = SC = 0
for a, b in att.items():
    if a in mu:
        print(' attach', b, mu[a])
        SA += mu[a]
for c, bb in cro.items():
    if c in mu:
        print(' cross', bb, mu[c])
        SC += mu[c]
print('RHS', -SA - SC)
