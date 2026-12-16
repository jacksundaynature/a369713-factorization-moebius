# 命題 3、論文 1 の 14/15 元、予想 A の小さい例の独立検証
from lib import *

def P(elems):
    elems = list(elems); return elems, leq_matrix(elems)

def low(x):
    return P(lower_interval(tuple(canon(x))))

# 1. 命題 3
a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
ab = vadd(a, b); abc = vadd(ab, c)
lo = canon([a, b, c, ab]); hi = canon([ab, abc])
I = interval_from(V((2, 2, 1)), lo, hi)
mid = [z for z in I if len(z) == 3]
print("Prop3 interval size", len(I), "middle", len(mid), mid)

# 2. 全ての V_ν(質量 ≤ 6)の階数 2 の下側区間の中間元の最大数
mx = 0; mxr3 = []
target_elems, target_L = P(interval_from(V((5,)), ((2,), (1,), (1,), (1,)), ((5,),)))
print("V(5) [1112,5] size", len(target_elems), target_elems)
found_r3 = []
for n in range(1, 7):
    for lam in partitions_int(n):
        for x in V(lam):
            r = n - len(x)
            if r == 2:
                L = lower_interval(x)
                mx = max(mx, sum(1 for z in L if len(z) == n - 1))
            if r == 3:
                L = lower_interval(x)
                if len(L) == 6:
                    E, M = P(L)
                    if poset_iso(E, M, target_elems, target_L): found_r3.append((lam, x))
print("max middle in rank-2 lower intervals (mass<=6):", mx)
print("rank-3 lower intervals iso to V(5)[1112,5]:", found_r3)

# 3. 論文 1 の 14 元と 15 元
x = canon([a, b, ab, c])
print("paper1 upper [a|b|ab|c,1] size", sum(1 for z in V((2, 2, 1)) if refines(x, z)),
      " |Pi_4| =", len(V((1, 1, 1, 1))))

# 4. 予想 A の表の小さい行
A2 = lambda *vs: canon(list(vs))
x1, y1 = (1, 0, 0), (0, 1, 0)
def mono(ea, eb, ec=0): return (ea, eb, ec)
tests = [
    ("3: {a2,a2} {ab,ab} V(3)", [low([mono(2,0), mono(2,0)]), low([mono(1,1), mono(1,1)]), P(V((3,)))]),
    ("5: {a2,a3} V(4)", [low([mono(2,0), mono(3,0)]), P(V((4,)))]),
    ("7: {b2,ab2} {ab,ab2} V(3,1)", [low([mono(0,2), mono(1,2)]), low([mono(1,1), mono(1,2)]), P(V((3, 1)))]),
    ("12: {b2,ab3} V(4,1)", [low([mono(0,2), mono(1,3)]), P(V((4, 1)))]),
    ("12: {ab,ab3} {b2,ab,ab2}", [low([mono(1,1), mono(1,3)]), low([mono(0,2), mono(1,1), mono(1,2)])]),
    ("15: {bc2,ac2} {ab2,a2b}", [low([mono(0,1,2), mono(1,0,2)]), low([mono(1,2), mono(2,1)])]),
    ("16: {b2,ab2,ab2} {ab,ab2,ab2}", [low([mono(0,2), mono(1,2), mono(1,2)]), low([mono(1,1), mono(1,2), mono(1,2)])]),
    ("26: {ab3,a2b} {b2,ab2,a2b} {bc,bc2,ac2}", [low([mono(1,3), mono(2,1)]), low([mono(0,2), mono(1,2), mono(2,1)]),
                                              low([mono(0,1,1), mono(0,1,2), mono(1,0,2)])]),
    ("34: {bc,ac2,abc} {b2c,ac,abc}", [low([mono(0,1,1), mono(1,0,2), mono(1,1,1)]), low([mono(0,2,1), mono(1,0,1), mono(1,1,1)])]),
]
for name, ps in tests:
    sizes = [len(p[0]) for p in ps]
    isos = [poset_iso(ps[0][0], ps[0][1], q[0], q[1]) for q in ps[1:]]
    print(name, "sizes", sizes, "iso to first:", isos)

# 族 1 の k = 5, 6
for k in (5, 6):
    A_ = P(V((k, 1))); B_ = low([mono(0, 2), mono(1, k - 1)])
    print(f"ab^{k}: |V({k},1)|={len(A_[0])}, |[0,{{b2,ab^{k-1}}}]|={len(B_[0])}")
for k in (5, 6, 7):
    A_ = P(V((k,))); B_ = low([mono(2, 0), mono(k - 1, 0)])
    print(f"a^{k}: |V({k})|={len(A_[0])}, |[0,{{a2,a^{k-1}}}]|={len(B_[0])}", poset_iso(A_[0], A_[1], B_[0], B_[1]) if len(A_[0]) == len(B_[0]) else "")
# 対照: 同型でないはずのもの
E1 = low([mono(1, 1), mono(1, 2)]); E2 = low([mono(0, 2), mono(2, 1)])
print("control {ab,ab2} vs {b2,a2b}", len(E1[0]), len(E2[0]), poset_iso(E1[0], E1[1], E2[0], E2[1]))
