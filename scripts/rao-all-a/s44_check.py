"""Brute-force check of the ANS-178 interval in S_{4,4} with poset.py (general-b definition)."""
import itertools, numpy as np
from poset import multiset_partitions, leq_V, in_S
from homology import reduced_betti
E = [x for x in multiset_partitions(4, 4) if in_S(x)]
R, B = (1, 0), (0, 1)
P = lambda *bl: tuple(sorted(bl))
x = P(R, R, B, B, (2, 0), (0, 2)); y = P((2, 2), (2, 2))
assert x in E and y in E and leq_V(x, y)
I = [z for z in E if z not in (x, y) and leq_V(x, z) and leq_V(z, y)]
claimed = [P(R,R,B,B,(2,2)), P(R,B,B,(1,2),(2,0)), P(R,R,B,(0,2),(2,1)), P(R,B,(0,2),(1,1),(2,0)),
           P(B,B,(2,0),(2,2)), P(B,(0,2),(2,0),(2,1)), P(R,B,(1,1),(2,2)), P(R,B,(1,2),(2,1)),
           P(R,R,(0,2),(2,2)), P(R,(0,2),(1,2),(2,0)), P(B,(2,1),(2,2)), P((0,2),(2,0),(2,2)), P(R,(1,2),(2,2))]
print('elements in S_{4,4}', len(E), '| open interval size', len(I), '| equals the 13 listed:', sorted(I) == sorted(claimed))
idx = {z: i for i, z in enumerate(claimed)}
lt = lambda u, v: u != v and leq_V(u, v)
cov = sorted((idx[u], idx[v]) for u in I for v in I if lt(u, v) and not any(lt(u, w) and lt(w, v) for w in I))
table = {4:[0,1],5:[2,3],6:[0,3],7:[1,2],8:[0,2],9:[1,3],10:[4,5,6,7],11:[4,5,8,9],12:[6,7,8,9]}
want = sorted((l, u) for u, ls in table.items() for l in ls)
print('covers', len(cov), '| equal to the table:', cov == want)
print('in S_{4,4}: x in S', in_S(x), 'y in S', in_S(y))
up = {u: set(v for v in I if lt(u, v)) for u in I}
for p in (2, 3, 5, 7):
    print('p', p, 'reduced Betti of the open interval', reduced_betti(I, up, p))
