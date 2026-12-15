"""Implementation C for shapes (lam', 1^j), j>=1: labelled (simple-colour) blocks are all
distinguishable, so a maximal chain = interleaving of labelled merges (choices binom(l,2))
with a 'pure script' on the multiset lam' (pure merges by distinct vector pairs, and
absorptions of a distinct pure vector into one of the l labelled blocks).
H(pi, l) = binom(l,2) H(pi, l-1) + sum_{distinct pure pairs} H(pi', l) + sum_{distinct u} l*H(pi-u, l),
H(empty, 1) = 1.  Gives C(lam',1^j) = H(bottom(lam'), j)."""
import sys
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction as F
from core import Shape

def make(lamp):
    S = Shape(lamp if lamp else (1,))
    bottom = S.bottom if lamp else ()
    @lru_cache(None)
    def H(pi, l):
        if not pi and l == 1:
            return 1
        tot = 0
        if l >= 2:
            tot += comb(l, 2) * H(pi, l - 1)
        if pi:
            for y in S.covers(pi) if len(pi) >= 2 else ():
                tot += H(y, l)
            for u in set(pi):
                lst = list(pi); lst.remove(u)
                tot += l * H(tuple(lst), l)
        return tot
    return bottom, H

if __name__ == "__main__":
    lamp = tuple(int(t) for t in sys.argv[1].split(",")) if sys.argv[1] != "-" else ()
    bottom, H = make(lamp)
    J = int(sys.argv[2])
    print(lamp, [H(bottom, j) for j in range(1, J + 1)])
