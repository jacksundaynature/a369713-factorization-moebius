"""images of simple elements under non-monomial automorphisms (section-4 examples of ANS-263)"""
from lib264 import *
nu = lambda p: tuple(b for b in p if deg(b) >= 2)
for bl in [[(0,1,2),(1,0,2)], [(0,2),(1,2)], [(1,1),(1,3)], [(0,2),(1,2),(3,1)]]:
    E, dn, up = down_set(bl)
    for m in find_isos((dn, up), (dn, up), want_all=True):
        bad = [(nu(E[i]), nu(E[m[i]])) for i in m if len(nu(E[i])) == 1 and len(nu(E[m[i]])) != 1]
        if bad: print(bl, 'moved:', sum(m[i] != i for i in m), 'simple -> non-simple:', bad)
