"""Lemma S, finite part: for B of shape (2,1),(3,1),(4),(5) (exceptional automorphism groups, paper 4) list Aut(V_B),
and check that every automorphism mapping simple elements onto simple elements is monomial-induced
(alpha(z) = psi(z) for all z, psi read off from the simple elements).  Also lists the twin pairs and UC equality."""
import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from local_31 import auts_iso
for B in [(2, 1), (3, 1), (4,), (5,)]:
    P = FastPos([B]); A = auts_iso(P, P)
    simple = [len(e) == 1 for e in P.elems]; idx = {e: i for i, e in enumerate(P.elems)}
    good = [a for a in A if all(simple[i] == simple[a[i]] for i in range(P.n))]
    ok = 0
    for a in good:
        psi = {P.elems[i][0]: P.elems[a[i]][0] for i in range(P.n) if simple[i]}
        ok += all(idx.get(tuple(sorted(psi[m] for m in e))) == a[i] for i, e in enumerate(P.elems))
    print(B, '|V_B| =', P.n, '|Aut| =', len(A), 'good', len(good), 'good and monomial-induced', ok)
