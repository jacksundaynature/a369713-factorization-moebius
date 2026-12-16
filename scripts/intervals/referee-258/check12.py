# 定理 1・2 と系の独立検証(質量 ≤ N の全形・全元)
import sys
from itertools import product
from lib import *

N = int(sys.argv[1]) if len(sys.argv) > 1 else 6

def is_free(types, m):
    s = len(types)
    for cS in product(*[range(a + 1) for a in m]):
        if not any(cS): continue
        for cT in product(*[range(a + 1) for a in m]):
            if not any(cT): continue
            if any(a and b for a, b in zip(cS, cT)): continue
            if [a + b for a, b in zip(cS, cT)] == list(m): continue
            sS = tuple(sum(c * t[k] for c, t in zip(cS, types)) for k in range(len(types[0])))
            sT = tuple(sum(c * t[k] for c, t in zip(cT, types)) for k in range(len(types[0])))
            if sS == sT: return False
    return True

stat1 = Counter(); stat2 = Counter(); bad = []
nel = 0
for n in range(1, N + 1):
    for lam in partitions_int(n):
        Vl = V(lam)
        for x in Vl:
            nel += 1
            # ---- 定理 1 ----
            W = Counter(x); types = sorted(W); m = tuple(W[t] for t in types)
            up = [z for z in Vl if refines(x, z)]
            Vm = mset_partitions(m)
            def phi(P):
                return canon([tuple(sum(c * t[k] for c, t in zip(blk, types)) for k in range(len(lam))) for blk in P])
            img = [phi(P) for P in Vm]
            assert set(img) == set(up), ("surj", lam, x)
            bij = len(set(img)) == len(Vm)
            fr = is_free(types, m)
            iso_ok = None
            if bij:
                iso_ok = all(refines(Vm[i], Vm[j]) == refines(img[i], img[j])
                             for i in range(len(Vm)) for j in range(len(Vm)))
            stat1[(fr, bij, iso_ok)] += 1
            if fr != bij or iso_ok is False: bad.append(("T1", lam, x))
            # ---- 定理 2 と系 ----
            low = [z for z in Vl if refines(z, x)]
            assert set(low) == set(lower_interval(x)), ("surj2", lam, x)
            k = len(x)
            cond = all(sum(min(a, b) for a, b in zip(x[i], x[j])) <= 1 for i in range(k) for j in range(i + 1, k))
            prodsize = 1
            for b in x: prodsize *= len(mset_partitions(b))
            eq = (len(low) == prodsize)
            if cond != eq: bad.append(("C2", lam, x))
            # 成分
            idx = list(range(k)); par = list(range(k))
            def f(i):
                while par[i] != i: i = par[i]
                return i
            for i in range(k):
                for j in range(i + 1, k):
                    if mass(x[i]) >= 2 and mass(x[j]) >= 2 and sum(min(a, b) for a, b in zip(x[i], x[j])) >= 2:
                        par[f(i)] = f(j)
            comps = {}
            for i in range(k): comps.setdefault(f(i), []).append(x[i])
            comps = list(comps.values())
            Ls = [lower_interval(tuple(c)) for c in comps]
            tuples = list(product(*Ls))
            ims = [canon(sum(t, ())) for t in tuples]
            ok2 = (len(set(ims)) == len(tuples) and set(ims) == set(low))
            if ok2 and len(tuples) <= 120:
                ok2 = all(all(refines(a, b) for a, b in zip(tuples[i], tuples[j])) == refines(ims[i], ims[j])
                          for i in range(len(tuples)) for j in range(len(tuples)))
            stat2[(cond, eq, ok2, len(comps) < k)] += 1
            if not ok2: bad.append(("T2", lam, x))
print("N =", N, "elements", nel)
print("T1 (free, bij, orderiso):", dict(stat1))
print("T2 (cond, card_eq, compiso, nontrivial_comp):", dict(stat2))
print("bad:", bad[:20], len(bad))
