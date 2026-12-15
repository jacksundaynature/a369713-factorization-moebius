import sys, time
from itertools import permutations
from math import comb, factorial
from collections import Counter
sys.setrecursionlimit(10000)
from vlam import build, aut_order, partitions_int


def G_image(lam, elems, idx):
    d = len(lam)
    imgs = set()
    for p in permutations(range(d)):
        if all(lam[p[i]] == lam[i] for i in range(d)):
            # colour i -> p[i]
            def act(e):
                return tuple(sorted(tuple(b[q] for q in inv) for b in e))
            inv = [0] * d
            for i in range(d):
                inv[p[i]] = i
            imgs.add(tuple(idx[act(e)] for e in elems))
    return len(imgs)


def Gorder(lam):
    r = 1
    for v in Counter(lam).values():
        r *= factorial(v)
    return r


maxmass = int(sys.argv[1])
skip = set(sys.argv[2:])
for N in range(1, maxmass + 1):
    for lam in partitions_int(N):
        if str(lam).replace(" ", "") in skip:
            continue
        t = time.time()
        elems, idx, up, down, rank = build(lam)
        d = len(lam)
        a = sum(1 for x in lam if x >= 2)
        atoms = sum(1 for i in range(len(elems)) if rank[i] == 1)
        T = sum(1 for i in range(len(elems)) if rank[i] == 2 and len(down[i]) == 3)
        assert atoms == comb(d, 2) + a, (lam, atoms)
        assert T == comb(d, 3), (lam, T)
        A = aut_order(up, down, rank)
        gi = G_image(lam, elems, idx)
        flag = "" if (A == gi and gi == Gorder(lam)) else "  <-- EXCEPTION"
        print(f"{lam} |V|={len(elems)} |Aut|={A} |G|={Gorder(lam)} |G image|={gi} t={time.time()-t:.1f}s{flag}", flush=True)
