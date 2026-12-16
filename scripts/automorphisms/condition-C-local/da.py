# check: (1) universal coatoms = singletons + {p^k, n/p^k} (2<=k<=(e+1)/2, or R prime: 2<=k<=e-1)
#        (2) DA graph (two common lower covers) on universal coatoms: components = U_p (e_p>=3) and isolated small singletons
from explore1 import *
from univ import universal
import sys
def ppow(c, lam):
    # return (i,k) if c = {p_i^k, n/p_i^k}
    for b in c:
        nz = [j for j, x in enumerate(b) if x]
        if len(nz) == 1: return (nz[0], b[nz[0]])
    return None
bad = 0
for Om in range(3, int(sys.argv[1])+1):
    for lam in partitions(Om):
        if len(lam) == 1: continue
        cs = coatoms(lam)
        lc = {c: lowercovers(c) for c in cs}
        U = [c for c in cs if universal(c, lam)]
        # (1)
        for c in U:
            pk = ppow(c, lam)
            ok = False
            if pk:
                i, k = pk; e = lam[i]; R = [x for j, x in enumerate(lam) if j != i]
                if k == 1 or (2 <= k <= e-1 and (2*k <= e+1 or R == [1])): ok = True
                if k == e and False: ok = True
            if not ok: print('U-form fails', lam, c); bad += 1
        pred = set()
        for i in range(len(lam)):
            e = lam[i]; R = [x for j, x in enumerate(lam) if j != i]
            for k in range(1, max(e, 2)):
                if k == 1 or 2*k <= e+1 or R == [1]:
                    a = tuple(k if j == i else 0 for j in range(len(lam)))
                    pred.add(norm((a, sub(lam, a))))
            if lam[i] == 1 or lam[i] == 2:
                pass
        if pred != set(U): print('U-set mismatch', lam, sorted(pred ^ set(U))); bad += 1
        # (2) components
        adj = {c: [d for d in U if d != c and len(lc[c] & lc[d]) == 2] for c in U}
        seen = set(); comps = []
        for c in U:
            if c in seen: continue
            st = [c]; comp = set([c])
            while st:
                x = st.pop()
                for y in adj[x]:
                    if y not in comp: comp.add(y); st.append(y)
            seen |= comp; comps.append(comp)
        for comp in comps:
            primes = {ppow(c, lam)[0] for c in comp}
            if len(primes) != 1: print('comp mixes primes', lam, comp); bad += 1
            i = primes.pop()
            expect = {c for c in U if ppow(c, lam)[0] == i}
            if comp != expect: print('comp not full U_p', lam, comp, expect); bad += 1
            # completeness inside
            if len(comp) > 1:
                for c in comp:
                    if len(adj[c]) != len(comp) - 1: print('not complete', lam, c, len(adj[c]), len(comp)); break
print('bad', bad)
