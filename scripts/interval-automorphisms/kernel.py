"""Kernel of the action of Aut(down t) on the atoms: its order (method A with all atoms
fixed) against 4^a 2^b, a = number of components of N(t) of kind <u5>, b = number of
components of the other eight small kinds."""
import sys, json, time
from autlib import *
from common import tops_mass, iso_exists

BOUND = int(sys.argv[1])
NP = [(s, Poset(parse(s))) for s in NINE]
cache = {}
bad = []
t0 = time.time()
n = 0
for t in tops_mass(BOUND):
    if not t:
        continue
    n += 1
    p = Poset(t)
    atoms = [i for i in range(len(p.el)) if p.r[i] == 1]
    k = aut_order(p, atoms)
    pred = 1
    for K in components(nf(t)):
        K = canon(K)
        if K not in cache:
            q = Poset(K)
            cache[K] = next((s for s, p9 in NP if p9.key == q.key and iso_exists(p9, q)), None)
        if cache[K] == "u5":
            pred *= 4
        elif cache[K]:
            pred *= 2
    if k != pred:
        bad.append((fmt(t), k, pred))
print(json.dumps({"bound": BOUND, "multisets": n, "mismatches": bad, "seconds": round(time.time() - t0, 1),
                  "small_component_types": sorted(fmt(K) + ":" + v for K, v in cache.items() if v)}))
