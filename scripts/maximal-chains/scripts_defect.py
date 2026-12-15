"""Pure scripts of lam' (multiset of colour atoms): events = merge two pure blocks (distinct
vector pair) or absorb one pure block (distinct vector) into a labelled block.
For each script record its type w in {m,a}^k and whether it is 'defective': some event
involves a block of vector u (|u|>=2) while >=2 blocks of vector u are present, and the
event is not the merge u+u.  For lam' in {(4),(5),(2,2),(3,2)} at most two equal
non-singleton blocks can ever coexist, so (lemma, ANS-236 Sec.5) the number of lift
orbits of the chain is 1 + [defective], and O - C = M_j * sum_{defective S} T_{w(S)}(j)."""
import sys
from collections import Counter
from fractions import Fraction as F
from math import factorial
from defect_check import T

def scripts(lamp):
    d = len(lamp)
    units = []
    for i, l in enumerate(lamp):
        v = [0]*d; v[i] = 1; units += [tuple(v)]*l
    out = Counter()  # (w, defective) -> count
    def size(v): return sum(v)
    def rec(state, w, defect):
        if not state:
            out[(w, defect)] += 1; return
        cnt = Counter(state)
        vals = sorted(cnt)
        def isdef(involved, pairmerge_same):
            for u in involved:
                if size(u) >= 2 and cnt[u] >= 2 and not pairmerge_same:
                    return True
            return False
        # absorb
        for u in vals:
            st = list(state); st.remove(u)
            rec(tuple(sorted(st)), w+'a', defect or isdef([u], False))
        # merge distinct pairs
        for a in range(len(vals)):
            for b in range(a, len(vals)):
                u, v = vals[a], vals[b]
                if u == v and cnt[u] < 2: continue
                st = list(state); st.remove(u); st.remove(v)
                st.append(tuple(x+y for x, y in zip(u, v)))
                rec(tuple(sorted(st)), w+'m', defect or isdef([u, v], u == v))
    rec(tuple(sorted(units)), '', False)
    return out

M = lambda j: F(factorial(j)*factorial(j-1), 2**(j-1))
if __name__ == "__main__":
    for lamp in [(4,), (2, 2), (5,), (3, 2)]:
        k = sum(lamp); sc = scripts(lamp)
        ok = True
        for j in range(1, 2*k+6):
            D = M(j)*sum(c*T(j, w) for (w, df), c in sc.items() if df)
            n = j+k
            ok &= (D == F(factorial(n)*factorial(n-3), 15*2**(n-1)))
        # also C via scripts (sanity): C = M_j sum_all T_w
        from simple_dp import make
        b, H = make(lamp)
        okC = all(M(j)*sum(c*T(j, w) for (w, df), c in sc.items()) == H(b, j) for j in range(1, 6))
        print(lamp, "defect scripts:", sum(c for (w, df), c in sc.items() if df),
              "D == n!(n-3)!/(15 2^(n-1)) for j=1..", 2*k+5, ":", ok, "| C via scripts ok:", okC)
