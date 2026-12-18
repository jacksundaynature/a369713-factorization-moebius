"""Example 6.2, Theorem 9.5 (k=1,2), Example 9.7, Example 9.14, pitfall W={1^6},y={6}: Aut / SP / RP / local."""
from core import *
from tables274 import stats
L = lambda *v: [(x,) for x in v]
ex = {'6.2': (L(3, 5, 4, 4, 4), L(8, 12)),
      '9.5 k=1': (L(3, 5, 4, 4, 4, 4, 4), L(8, 8, 12)),
      '9.5 k=2': (L(3, 5, 4, 4, 4, 4, 4, 4, 4), L(8, 8, 8, 12)),
      '9.7': (L(1, 1, 3, 3, 5), L(6, 7)),
      '9.14': (L(1, 2, 3, 4, 4, 6, 6), L(5, 7, 14)),
      'pitfall': (L(1, 1, 1, 1, 1, 1), L(6))}
for k, (W, y) in ex.items():
    P = Interval(W, y, 1)
    print(k, 'size', P.size(), 'sumfree', P.sumfree, 'reals', len(P.reals), '(Aut,SP,RP,local)=', stats(P), flush=True)
P = Interval(L(1, 1, 1, 1, 1, 1), L(6), 1)
Y = P.idx[P.bracket((((1,),) * 3, ((1,),) * 3))]
X = P.idx[key(L(2, 4))]
Lw = P.idx[key(L(1, 2, 3))]
print('pitfall: L<Y', Lw in P.dn[Y], 'L<X', Lw in P.dn[X], 'LC(Y)', [P.elems[i] for i in P.dn[Y]], 'LC(X)', [P.elems[i] for i in P.dn[X]])
