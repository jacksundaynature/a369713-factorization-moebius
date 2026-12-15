"""Independent checks for ANS-246.
 (1) D computed from the actual Hasse diagram (vposet.build) == dinv.D_I / dinv.D_V   (mass <= 8)
 (2) max D over coatoms of V_nu <= 3                                                   (|nu| <= 12, combinatorial)
 (3) lower bounds of Lemma 2: alpha != beta: D(a) >= s(beta)-3 for a = {a1,a2,beta}, a1,a2 != beta;
                               alpha == beta: D(a) >= s(alpha)-1                       (N <= 12)
 (4) residual cases (N>=7) : rank vector of I differs from rank vector of every V_nu, |nu| = N-1,
     with V_nu's rank vector from the generating function (public rankvec.py), I's by enumeration.
"""
import sys
sys.path.insert(0, "../../public/a369713-factorization-moebius/scripts/automorphisms")
from vposet import build
from rankvec import rank_vector
from coatom_rv import shapes, coatoms, interval_rv
from dinv import D_I, D_V, kparts
from residual import pairs, s

ok = True

# (1)
cnt = 0
for N in range(4, 9):
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        top = idx[(tuple(lam),)] if len(lam) == 1 else None
        R = N - 1  # rank of top of V_lam

        def Dpos(topnode):
            # lower interval of topnode
            S = {topnode}; st = [topnode]
            while st:
                x = st.pop()
                for y in dn[x]:
                    if y not in S:
                        S.add(y); st.append(y)
            r0 = rk[topnode]
            co = [x for x in S if rk[x] == r0 - 1]
            res = {}
            for c in co:
                n = 0
                for w in dn[c]:
                    ups = [u for u in up[w] if u in S]
                    if len(ups) == 2:
                        n += 1
                res[el[c]] = n
            return res
        # V_lam itself
        topv = max(range(len(el)), key=lambda i: rk[i])
        DV = D_V(lam)
        if {tuple(sorted(k)): v for k, v in Dpos(topv).items()} != DV:
            ok = False; print("D_V mismatch", lam)
        for a, b in coatoms(lam):
            c = idx[tuple(sorted((a, b)))]
            DI = D_I(a, b)
            if {tuple(sorted(k)): v for k, v in Dpos(c).items()} != DI:
                ok = False; print("D_I mismatch", lam, a, b)
            cnt += 1
print("(1) Hasse-diagram D == combinatorial D on", cnt, "coatom intervals (mass<=8):", ok, flush=True)

# (2)
mx = 0
for n in range(2, 13):
    for nu in shapes(n):
        mx = max(mx, max(D_V(nu).values(), default=0))
print("(2) max D over all V_nu, |nu|<=12:", mx, flush=True)
if mx > 3:
    ok = False

# (3)
viol = 0; tested = 0
for N in range(4, 13):
    for lam in shapes(N):
        for a, b in coatoms(lam):
            if min(sum(a), sum(b)) < 2:
                continue
            D = D_I(a, b)
            for al, be in ((a, b), (b, a)):
                for sp in kparts(al, 2):
                    if al != be and be in sp:
                        continue
                    key = tuple(sorted(sp + (be,)))
                    bound = s(be) - 3 if al != be else s(al) - 1
                    tested += 1
                    if D[key] < bound:
                        viol += 1; print("bound violated", lam, al, be, sp, D[key], bound)
print("(3) lower bounds tested:", tested, "violations:", viol, flush=True)
if viol:
    ok = False

# (4)
res = []
for L, (A, B) in pairs(6, 4):
    if sum(L) >= 7 and len([x for x in L if x]) >= 2 and max(D_I(A, B).values()) <= 3:
        res.append((L, A, B))
RV = {}
for L, A, B in res:
    N = sum(L)
    if N - 1 not in RV:
        RV[N - 1] = {rank_vector(nu): nu for nu in shapes(N - 1)}
    rv = interval_rv(A, B)
    hit = RV[N - 1].get(rv)
    print("   N=%d lam=%s {%s,%s}: rank vector equal to some V_nu? %s" % (N, L, A, B, hit))
    if hit is not None:
        ok = False
print("(4) residual cases with N>=7:", len(res), flush=True)
print("ALL OK" if ok else "FAILURE")
