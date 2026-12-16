# §4 の表(質量 ≤ 6 の列)と、自由でない x の上側区間が別の V_ν と同型になるかの独立検証
import sys
from lib import *

def sig(L):
    n = len(L)
    down = [sum(L[j][i] for j in range(n)) for i in range(n)]
    up = [sum(L[i][j] for j in range(n)) for i in range(n)]
    base = [(down[i], up[i]) for i in range(n)]
    s = []
    for i in range(n):
        d = tuple(sorted(base[j] for j in range(n) if L[j][i] and j != i))
        u = tuple(sorted(base[j] for j in range(n) if L[i][j] and j != i))
        s.append((base[i], d, u))
    return (n, tuple(sorted(s)))

class Classes:
    def __init__(self): self.d = {}
    def add(self, E, L):
        k = sig(L); lst = self.d.setdefault(k, [])
        for idx, (E2, L2) in enumerate(lst):
            if poset_iso(E, L, E2, L2): return (k, idx)
        lst.append((E, L)); return (k, len(lst) - 1)
    def find(self, E, L):
        k = sig(L)
        for idx, (E2, L2) in enumerate(self.d.get(k, [])):
            if poset_iso(E, L, E2, L2): return (k, idx)
        return None

def sub(E, L, keep):
    idx = [i for i in range(len(E)) if keep[i]]
    return [E[i] for i in idx], [[L[i][j] for j in idx] for i in idx]

# 下側区間の DB(質量 ≤ 6)
DB = Classes()
for n in range(1, 7):
    for lam in partitions_int(n):
        for x in V(lam):
            E = lower_interval(x); DB.add(E, leq_matrix(E))
print("lower-interval classes (mass<=6):", sum(len(v) for v in DB.d.values()))

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for n in range(2, NMAX + 1):
    for lam in partitions_int(n):
        E = V(lam); L = leq_matrix(E); N = len(E)
        lowC = Classes(); allC = Classes(); nint = 0
        for i in range(N):
            for j in range(N):
                if not L[i][j]: continue
                nint += 1
                keep = [L[i][k] and L[k][j] for k in range(N)]
                Ei, Li = sub(E, L, keep)
                allC.add(Ei, Li)
                if all(L[k][i] for k in range(N) if True) or i == min(range(N), key=lambda k: len(E[k]) * -1):
                    pass
        # 下側区間: i = 0̂(ブロック数最大の元)
        z0 = max(range(N), key=lambda k: len(E[k]))
        for j in range(N):
            keep = [L[z0][k] and L[k][j] for k in range(N)]
            lowC.add(*sub(E, L, keep))
        reps = [r for v in allC.d.values() for r in v]
        nonlow = []
        for (Er, Lr) in reps:
            rank = len(Er[0]) - len(Er[-1]) if Er else 0
            ranks = [len(e) for e in Er]; rank = max(ranks) - min(ranks)
            if DB.find(Er, Lr) is None: nonlow.append(rank)
        print(lam, "|V|", N, "intervals", nint, "lowerclasses", sum(len(v) for v in lowC.d.values()),
              "allclasses", len(reps), "nonlower(ranks)", sorted(nonlow))

# 自由でない x の上側区間が V_ν と同型になるか(質量 ≤ 6)
from collections import Counter
VDB = {}
for k in range(1, 7):
    for nu in partitions_int(k):
        En = V(nu); VDB.setdefault(len(En), []).append((nu, En, leq_matrix(En)))
hits = []
for n in range(1, 7):
    for lam in partitions_int(n):
        Vl = V(lam)
        for x in Vl:
            W = Counter(x); m = tuple(sorted(W.values(), reverse=True))
            up = [z for z in Vl if refines(x, z)]
            if len(up) == len(mset_partitions(m)): continue  # 自由(定理 1)
            Lu = leq_matrix(up)
            for nu, En, Ln in VDB.get(len(up), []):
                if poset_iso(up, Lu, En, Ln): hits.append((lam, x, m, nu))
print("non-free x with [x,1] iso to some V_nu:", hits)
