"""Conjecture C, base: every x with >= 2 nonunit blocks and rank r <= 4 (all elements of all V_lambda,
|lambda| <= 8, cover every multiset of nonunit blocks of rank <= 4), compared with every V_B, |B| = r+1.
Reports the shapes B for which V_B is isomorphic to some such [0,x], with all witnesses x up to colour change."""
import sys, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259')
from vposet import Poset, isomorphic, partitions, build_up, bottom_of, wl_hash
from q23help import canon_blocks
from lib import FastPos
t0 = time.time()
def vp(x):
    p = FastPos(x); q = Poset.__new__(Poset); q.n = p.n; q.elems = p.elems; q.up = p.up; q.dn = p.dn; q.rank = p.rank; return q
VB = {}
for n in range(2, 6):
    for lam in partitions(n):
        P = vp([lam]); VB[lam] = (P, wl_hash(P))
seen = set(); hits = {}
for n in range(2, 9):
    for lam in partitions(n):
        for x in build_up(bottom_of(lam)):
            nb = [b for b in x if sum(b) >= 2]
            if len(nb) < 2: continue
            r = sum(sum(b) - 1 for b in nb)
            if r > 4: continue
            key = canon_blocks(nb)
            if key in seen: continue
            seen.add(key)
            P = vp(nb); h = wl_hash(P)
            for B, (Q, hq) in VB.items():
                if sum(B) == r + 1 and Q.n == P.n and hq == h and isomorphic(P, Q):
                    hits.setdefault(B, []).append(key)
print('multi-block x of rank <= 4 (up to colours):', len(seen))
for B in sorted(VB, key=lambda b: (sum(b), b)):
    print(B, '|V_B| =', VB[B][0].n, ' multi-block partners:', hits.get(B, []))
print('time %.1f' % (time.time() - t0))
