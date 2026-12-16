"""Search for small x (4 blocks, <= C colours, mass <= M) with a valid GROUP swap (u<->v on a 2-block subset S,
shared monomials between S and the rest pointwise invariant and unchanged by the swap) whose result is not
reachable from x by R2/R3 moves (I3 is excluded by requiring a block of degree >= 4).  Prints the smallest masses."""
import sys, time
from itertools import combinations_with_replacement, combinations, product
from rules import *
C = int(sys.argv[1]); M = int(sys.argv[2]); t0 = time.time()
monos = [m for m in product(range(5), repeat=C) if 2 <= sum(m) <= 4]
def connected(bl):
    n = len(bl); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j not in seen and sum(min(p, q) for p, q in zip(bl[i], bl[j])) >= 2: seen.add(j); st.append(j)
    return len(seen) == n
done = set(); found = []
for bl in combinations_with_replacement(monos, 4):
    if sum(map(sum, bl)) > M or max(map(sum, bl)) < 4: continue
    if any(all(b[c] == 0 for b in bl) for c in range(C)): continue
    if not connected(bl): continue
    key = canon(list(bl))
    if key in done: continue
    done.add(key)
    bl = [tuple(b) for b in key]
    for S in [(0, 1), (0, 2), (0, 3)]:
        Sb = [bl[i] for i in S]; Rb = [bl[i] for i in range(4) if i not in S]
        d = len(bl[0])
        shared = {m for B in Sb for m in submonos(B) if any(le(m, R) for R in Rb)}
        for u, v in combinations(range(d), 2):
            sw = lambda m: tuple(m[v] if c == u else m[u] if c == v else m[c] for c in range(d))
            if any(sw(m) != m for m in shared): continue
            Sb2 = [sw(B) for B in Sb]
            shared2 = {m for B in Sb2 for m in submonos(B) if any(le(m, R) for R in Rb)}
            if shared2 != shared: continue
            y = canon(Sb2 + Rb)
            if y == key: continue
            if y not in closure(list(key), limit=5000):
                found.append((sum(map(sum, key)), key, y))
                break
print('candidates', len(done), 'counterexamples', len(found), '%.1fs' % (time.time() - t0))
for f in sorted(found)[:15]: print(f)
