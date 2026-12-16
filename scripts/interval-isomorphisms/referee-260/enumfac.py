# enumerate factors (connected components with >=2 non-unit blocks, and single blocks) of mass <= MAXM
import itertools, sys, pickle
from core import *

MAXM = int(sys.argv[1]) if len(sys.argv) > 1 else 7

def partitions(n):
    def rec(n, m):
        if n == 0: yield (); return
        for k in range(min(n, m), 0, -1):
            for r in rec(n - k, k): yield (k,) + r
    return list(rec(n, n))

singles = set()
for n in range(2, MAXM + 1):
    for p in partitions(n):
        singles.add(canon([tuple(p)]))

# multi-block connected components: grow by adding blocks, colors bounded by MAXM
comps = set()
NC = MAXM - 2  # connected multi-block with k>=2 blocks has at most mass-2 colors
monos = {}
for m in range(2, MAXM - 1):
    monos[m] = [p for p in itertools.product(range(m + 1), repeat=NC) if sum(p) == m]

def grow(blocks, tot):
    if len(blocks) >= 2 and connected(blocks):
        comps.add(canon(blocks))
    for m in range(2, MAXM - tot + 1):
        if m not in monos: continue
        for p in monos[m]:
            if blocks and p < blocks[-1]: continue
            grow(blocks + [p], tot + m)

# to keep it cheap: start, add blocks in nondecreasing order
grow([], 0)
print("singles", len(singles), "multi comps", len(comps))
pickle.dump((sorted(singles), sorted(comps)), open(f"factors{MAXM}.pkl", "wb"))
