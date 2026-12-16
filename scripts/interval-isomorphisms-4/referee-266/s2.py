"""(i) Lemma S2 / Prop 4.3: all partners of t1={u^3v,u^2}, t2={u^4v,u^2} and all isomorphisms."""
import sys, time
from lib266 import *

def show(m):
    s = ''
    for c, e in enumerate(m):
        if e: s += 'uvwxyzab'[c] + (str(e) if e > 1 else '')
    return s
def showe(e): return '{' + ','.join(show(m) for m in e) + '}'

def study(t, watch, maxcol=None):
    t0 = time.time()
    d = maxcol or 2 * len(atoms(t))
    t = pad(t, d)
    P = Poset(t)
    print('t =', showe(t), '|down| =', P.n, 'rank', P.rank(0), 'atoms', len(atoms(t)), 'colours<=', d)
    ps = partners(t, d)
    print('  partners:', [showe(c) for c in ps])
    for c in ps:
        Q = Poset(c)
        fs = isos(P, Q)
        print('  partner', showe(c), '#isos', len(fs))
        for f in fs:
            bad = [(showe(P.el[i]), showe(Q.el[f[i]])) for i in range(P.n) if P.simple(i) != Q.simple(f[i])]
            if bad: print('     iso with bad elements:', bad)
        for wm in watch:
            i = P.idx[(pad([wm], d)[0],)]
            nons = sum(1 for f in fs if not Q.simple(f[i]))
            print('     watch', show(pad([wm],d)[0]), ': #isos sending it to non-simple =', nons)
    print('  time %.1fs' % (time.time() - t0))

study([(3,1),(2,0)], [(3,1),(2,1),(3,0)])
study([(4,1),(2,0)], [(4,1),(3,1),(2,1),(4,0),(3,0)])
