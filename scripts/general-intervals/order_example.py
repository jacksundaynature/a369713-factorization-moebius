# Example 9.20 of the paper: independent check by the coordinating instance, written from the definitions.
# usage: python3 order_example.py        (30 blocks)
#        python3 order_example.py 27     (the smaller example)
#        python3 order_example.py 26     (the example with small values)
import itertools, os, sys
from collections import Counter
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'c3_counterexample.py')).read().split("R=reals(W,y)")[0]   # reals, groups, setparts, size from the parent's earlier checker
exec(src)
W = [376]*3 + [636]*2 + [1678]*2 + [2127, 2520] + [3344]*2 + [3346] + [3551]*2 + [5028, 5034, 7572] + [8166]*4 + [9230]*3 + [9432]*4 + [12546, 17562]
y = [17598, 24288, 28049, 28672, 31026, 43730]
if len(sys.argv) > 1 and sys.argv[1] == '27':
    W = [376]*3 + [636] + [1678]*2 + [2127] + [3344]*2 + [3346] + [3551]*2 + [7572] + [8166]*4 + [9230]*2 + [9432]*4 + [10698, 11750, 12546, 17562]
G1 = (8166, 3, 3551); G2 = (9432, 3, 376)
if len(sys.argv) > 1 and sys.argv[1] == '26':
    W = [56]*2 + [59, 116] + [166]*3 + [236]*2 + [285, 287] + [462]*2 + [802]*4 + [908]*2 + [1026]*4 + [1477, 1714, 1826]
    y = [1828, 2405, 2572, 2743, 3364, 3986]; G1 = (1026, 3, 908); G2 = (802, 3, 166)
assert sum(W) == sum(y) and len(W) in (26, 27, 30)

def typeG(g, u, k, v):
    # g a sorted tuple; of type G = u^k v^eps: g contained in G, g != uv, |g|>=2
    c = Counter(g); rest = [x for x in g if x != u]
    if c[u] > k or len(rest) > (1 if v is not None else 0) or (rest and rest[0] != v): return False
    return c[u] >= 2
def c12(W, y, u, k, v):
    R = reals(W, y); M = groups(R)
    G = tuple(sorted((u,)*k + ((v,) if v is not None else ())))
    c1 = bool(R) and all(G in r and all(c.count(u) <= 1 for c in r if c != G) for r in R)
    # if G occurs twice in a realization, the second copy has u more than once -> correctly rejected only if we remove one copy:
    c1 = c1 and all(sum(1 for c in r if c.count(u) >= 2) == 1 for r in R)
    tg = {sum(g) for g in M if typeG(g, u, k, v)}
    c2 = all(sum(h) not in tg for h in M if not typeG(h, u, k, v))
    return c1, c2
def replace(W, y, u, k, v):
    b = k*u + (v or 0); y2 = list(y); y2.remove(b)
    return sorted(W + [u]), sorted(y2 + [2*u, b - u])
def c3(W, y, u, k, v):
    W2, y2 = replace(W, y, u, k, v); R2 = reals(W2, y2); M2 = groups(R2)
    A = (u, u); B = tuple(sorted((u,)*(k-1) + ((v,) if v is not None else ())))
    def std(r):
        r = list(r)
        for c in (A, B):
            if c not in r: return False
            r.remove(c)
        return all(c.count(u) <= 1 for c in r)
    tg = {sum(g) for g in M2 if typeG(g, u, k, v)}
    return bool(R2) and all(std(r) for r in R2) and all(sum(h) not in tg for h in M2 if not typeG(h, u, k, v))
def candidates(W, y):
    # all classes u^k or u^k v (k>=2) that lie in every realization
    R = reals(W, y); out = []
    for c in set.intersection(*[set(r) for r in R]):
        cnt = Counter(c)
        if len(cnt) > 2: continue
        for u in cnt:
            k = cnt[u]; rest = [x for x in c if x != u]
            if k >= 2 and len(rest) <= 1: out.append((u, k, rest[0] if rest else None))
    return sorted(out, key=str)
def describe(name, W, y):
    R = reals(W, y); M = groups(R)
    sf = all(sum(g) not in W for g in M)
    red = all(any(len(c) >= 2 and sum(c) == b for r in R for c in r) for b in y)
    sums = Counter();
    vi = len(R) == 1 and len({sum(g) for g in M}) == len(M)
    print(name, "|W|", len(W), "y", sorted(y)); print("   realizations", len(R), "|M|", len(M), "sum-free", sf, "reduced", red, "one realization and all sums of groups distinct", vi)
    for (u, k, v) in candidates(W, y):
        a = c12(W, y, u, k, v); print("   candidate u=%s k=%s v=%s: C1,C2 = %s, C3 = %s" % (u, k, v, a, c3(W, y, u, k, v)))
    return R, M
def splits(W, y, R):
    # (P1) for a proper nonempty sub-multiset of y; entries of y are distinct here, so the assignment is forced
    assert len(set(y)) == len(y)
    n = 0; allcommon = True
    for m in range(1, len(y)):
        for S in itertools.combinations(sorted(y), m):
            cont = {tuple(sorted(x for c in r if sum(c) in S for x in c)) for r in R}
            if len(cont) != 1: continue
            n += 1
            M1 = groups([tuple(c for c in r if sum(c) in S) for r in R]); M2 = groups([tuple(c for c in r if sum(c) not in S) for r in R])
            if not (M1 & M2): allcommon = False; print("   split without common group:", S)
    print("   ordered splits with (P1):", n, "; every one has a group in both parts (so (P2) fails):", allcommon)
def refine(R, M):
    Rl = sorted(R); cls = {}
    for i, r in enumerate(Rl):
        for c in set(r):
            if len(c) >= 2: cls.setdefault(c, []).append((i, r.count(c)))
    below = {g: [h for h in {tuple(sorted(g[:i] + g[i+1:])) for i in range(len(g))} if len(h) >= 2] for g in M}
    above = {g: [] for g in M}
    for g in M:
        for h in below[g]: above[h].append(g)
    col = {g: (len(g), len(cls.get(g, []))) for g in M}; hist = []
    for rnd in range(12):
        rc = [tuple(sorted((col[c], r.count(c)) for c in set(r) if len(c) >= 2)) for r in Rl]
        new = {g: (col[g], tuple(sorted(col[h] for h in below[g])), tuple(sorted(col[h] for h in above[g])), tuple(sorted((rc[i], m) for i, m in cls.get(g, [])))) for g in M}
        ids = {c: j for j, c in enumerate(sorted(set(new.values()), key=repr))}
        col = {g: new[g] for g in M}
        hist.append(col)
    return hist
def compare(RA, MA, RB, MB):
    # colours are nested tuples built the same way on both sides, so they are comparable across the two sides
    def run(R, M):
        Rl = sorted(R); cls = {}
        for i, r in enumerate(Rl):
            for c in set(r):
                if len(c) >= 2: cls.setdefault(c, []).append((i, r.count(c)))
        below = {g: [h for h in {tuple(sorted(g[:i] + g[i+1:])) for i in range(len(g))} if len(h) >= 2] for g in M}
        above = {g: [] for g in M}
        for g in M:
            for h in below[g]: above[h].append(g)
        return Rl, cls, below, above
    SA = run(RA, MA); SB = run(RB, MB)
    colA = {g: (len(g), len(SA[1].get(g, []))) for g in MA}; colB = {g: (len(g), len(SB[1].get(g, []))) for g in MB}
    for rnd in range(1, 10):
        hA = Counter(colA.values()); hB = Counter(colB.values())
        print("   round", rnd - 1, "colours", len(hA), len(hB), "histograms equal:", hA == hB)
        if hA != hB: return False
        names = {c: j for j, c in enumerate(sorted(set(hA) | set(hB), key=repr))}   # rename jointly to keep colours small
        colA = {g: names[c] for g, c in colA.items()}; colB = {g: names[c] for g, c in colB.items()}
        def step(S, col, M):
            Rl, cls, below, above = S
            rc = [tuple(sorted((col[c], r.count(c)) for c in set(r) if len(c) >= 2)) for r in Rl]
            return {g: (col[g], tuple(sorted(col[h] for h in below[g])), tuple(sorted(col[h] for h in above[g])), tuple(sorted((rc[i], m) for i, m in cls.get(g, [])))) for g in M}
        nA = step(SA, colA, MA); nB = step(SB, colB, MB)
        if len(set(nA.values())) == len(set(colA.values())) and len(set(nB.values())) == len(set(colB.values())) and Counter(nA.values()) == Counter(nB.values()):
            print("   stable, histograms equal: refinement does not exclude a local gluing"); return True
        colA, colB = nA, nB
    return None

R, M = describe("(W,y)", W, y); splits(W, y, R)
for r in sorted(R): print("     ", [c for c in r if len(c) >= 2])
W1, y1 = replace(W, y, *G1); W2, y2 = replace(W, y, *G2)
R1, M1 = describe("F1", W1, y1); splits(W1, y1, R1)
for r in sorted(R1): print("     ", [c for c in r if len(c) >= 2])
R2, M2 = describe("F2", W2, y2); splits(W2, y2, R2)
for r in sorted(R2): print("     ", [c for c in r if len(c) >= 2])
print("class-size profiles F1:", sorted(tuple(sorted(len(c) for c in r)) for r in R1)); print("class-size profiles F2:", sorted(tuple(sorted(len(c) for c in r)) for r in R2))
print("groups by size F1:", sorted(Counter(len(g) for g in M1).items()), "F2:", sorted(Counter(len(g) for g in M2).items()))
print("refinement F1 vs F2:"); print("   result:", compare(R1, M1, R2, M2))
print("refinement F1 vs F1 (sanity):"); print("   result:", compare(R1, M1, R1, M1))

# sanity for the isomorphisms claimed by Theorem 5.2: numbers of elements of rank 1, 2, 3 (computed from the definition)
def lowranks(Wm, R, top=3):
    base = Counter(Wm); out = []
    def fams(cl, budget):
        # families of disjoint groups inside the classes cl (list), total rank (sum of |g|-1) exactly budget; yields (removed multiset, sums)
        if budget == 0: yield ((), ()); return
        if not cl: return
        c = cl[0]
        for p in setparts(c):
            blocks = [b for b in p if len(b) >= 2]; rk = sum(len(b) - 1 for b in blocks)
            if rk > budget: continue
            for rem, sm in fams(cl[1:], budget - rk):
                yield (tuple(x for b in blocks for x in b) + rem, tuple(sum(b) for b in blocks) + sm)
    for d in range(1, top + 1):
        Z = set()
        for r in R:
            for rem, sm in fams([c for c in r if len(c) >= 2], d):
                z = base - Counter(rem) + Counter(sm); Z.add(tuple(sorted(z.items())))
        out.append(len(Z))
    return out
print("elements of rank 1,2,3:", lowranks(W, R), lowranks(W1, R1), lowranks(W2, R2))
