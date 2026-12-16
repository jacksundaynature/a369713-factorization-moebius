from explore1 import *
import sys
def divides(u, a): return all(x <= y for x, y in zip(u, a))
def universal(c, lam):
    a, b = c
    for u in vecs_le(lam):
        if not any(u) or u == tuple(lam): continue
        if not (divides(u, a) or divides(a, u) or divides(u, b) or divides(b, u)): return False
    return True
if __name__ == '__main__':
 for Om in range(3, int(sys.argv[1])+1):
  for lam in partitions(Om):
    if len(lam) == 1: continue
    us = [c for c in coatoms(lam) if kind(c, lam) == 'N' and universal(c, lam)]
    if us: print(Om, lam, us)
