import json, sys
from mergeC import C
jobs = []
for n in range(3, 12): jobs.append((2,) + (1,)*(n-2))
for n in range(3, 12): jobs.append((3,) + (1,)*(n-3))
for j in range(0, 8):
    for lp in [(4,), (2,2)]: jobs.append(lp + (1,)*j)
for j in range(0, 7):
    for lp in [(5,), (3,2)]: jobs.append(lp + (1,)*j)
jobs.sort(key=sum)
for lam in jobs:
    if sum(lam) > int(sys.argv[1]): continue
    print(json.dumps(dict(lam=lam, C=C(lam))), flush=True)
