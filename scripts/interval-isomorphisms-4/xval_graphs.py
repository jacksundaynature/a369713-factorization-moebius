"""Check of partners.atom_sets: loop graphs (a distinct edges, no isolated vertex) up to isomorphism.
a <= 4: brute force over all edge sets.  a = 5: one-edge extensions of the (brute-force-checked) a = 4 list
(every 5-edge graph minus an edge is a 4-edge graph after dropping isolated vertices)."""
import sys
sys.path.insert(0, '../REQ-257')
from itertools import product, combinations
from q23help import canon_blocks
from partners import atom_sets
def brute(a):
    C = 2 * a; d2 = [m for m in product(range(3), repeat=C) if sum(m) == 2]; seen = set()
    for A in combinations(d2, a):
        used = [c for c in range(C) if any(m[c] for m in A)]
        seen.add(canon_blocks([tuple(m[c] for c in used) for m in A]))
    return seen
prev = None
for a in range(1, 5):
    b = brute(a); print(a, 'brute force', len(b), 'atom_sets', len(atom_sets(a)), flush=True); prev = b
ext = set()
for G in prev:
    k = len(G[0])
    for i in range(k + 2):
        for j in range(i, k + 2):
            C = max(k, i + 1, j + 1)
            if C - k == 2 and not (i == k and j == k + 1): continue
            e = tuple((c == i) + (c == j) for c in range(C))
            H = [tuple(m) + (0,) * (C - k) for m in G]
            if e in H: continue
            ext.add(canon_blocks(H + [e]))
print(5, 'extensions of the a=4 list', len(ext), 'atom_sets', len(atom_sets(5)), flush=True)
