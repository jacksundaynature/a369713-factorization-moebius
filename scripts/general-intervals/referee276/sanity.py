"""Sanity checks of ref276.py against counts printed in paper6.md.  Usage: python3 sanity.py"""
from ref276 import Pair, poset_of, iso, replace

cases = {
    '6.2': ((3, 5, 4, 4, 4), (8, 12), 11),
    '9.7': ((1, 1, 3, 3, 5), (6, 7), 11),
    '9.14': ((1, 2, 3, 4, 4, 6, 6), (5, 7, 14), 29),
}
for name, (W, y, n) in cases.items():
    P = Pair(W, y)
    Q = poset_of(W, y)
    print(name, 'D-size', P.size(), 'direct', Q.size(), 'paper', n, 'rho', P.rho, 'ranks', Q.rank_sizes())
print('6.2 vs 9.7 iso:', iso(poset_of(*cases['6.2'][:2]), poset_of(*cases['9.7'][:2])) is not None)
# Example 6.1, vectors (a,b) -> 1000a+b
enc = lambda a, b: 1000 * a + b
W = [enc(1, 0)] * 4 + [enc(0, 1)] * 2 + [enc(0, 2)] * 2 + [enc(0, 3)]
y = [enc(3, 1), enc(0, 4), enc(1, 4)]
P = Pair(W, y)
W2, y2 = replace(W, y, [(enc(1, 0), 3, enc(0, 1))])
P2 = Pair(W2, y2)
A, B = poset_of(W, y), poset_of(W2, y2)
print('6.1 sizes', P.size(), P2.size(), 'direct', A.size(), B.size(), 'rho', P.rho, P2.rho,
      '|M|', len(P.M), len(P2.M), 'ranks', A.rank_sizes(), 'iso', iso(A, B) is not None)
# Example 9.8
W = (38, 38, 40, 43, 70, 76, 77, 114, 116, 116, 116, 118, 119, 155)
y = (154, 194, 234, 306, 348)
P = Pair(W, y)
W2, y2 = replace(W, y, [(116, 3, None)])
P2 = Pair(W2, y2)
print('9.8 sizes', P.size(), P2.size(), 'rho', P.rho, P2.rho, 'sumfree', P.sumfree, P2.sumfree,
      'reduced', P.reduced, P2.reduced)
