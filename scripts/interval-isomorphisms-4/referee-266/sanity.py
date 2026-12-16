from lib266 import *
from math import comb
# sanity: |V(u^n)| = p(n) - p(n-1)? V(u^n) = partitions of n.  model counts partitions w/o parts... check sizes
def p(n):
    from functools import lru_cache
    @lru_cache(None)
    def q(n,k):
        if n==0: return 1
        if k==0: return 0
        return q(n,k-1)+(q(n-k,k) if n>=k else 0)
    return q(n,n)
for n in range(2,9):
    print(n, Poset([(n,)]).n, p(n))
print('V(3,1)', Poset([(3,1)]).n, 'V(2,1)', Poset([(2,1)]).n, 'V(4,1)', Poset([(4,1)]).n)
# count multiset partitions of {u,u,u,v}: 7 ; {u^4 v}: 12
for t in [[(3,1),(2,0)],[(4,1),(2,0)]]:
    print(t, Poset(t).n)
# number of loopy simple graphs check of candidates: atoms graphs w/ a edges
