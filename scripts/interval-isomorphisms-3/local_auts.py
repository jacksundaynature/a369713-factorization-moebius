# monomial-induced automorphisms of V_B for the exceptional shapes, versus all automorphisms (paper 4: 2,2,2,4)
import sys
sys.path.insert(0, '../REQ-259')
from lib import fast_with_order
from typeI import find_psi
for B in [(2, 1), (3, 1), (4,), (5,), (2, 2), (3,), (1, 1, 1)]:
    P = fast_with_order([B])
    ps = find_psi([B], [B], P, P, want_all=True)
    print(B, '|V_B| =', P.n, ' monomial-induced automorphisms:', len(ps), [{k: v for k, v in p.items() if k != v} for p in ps])
