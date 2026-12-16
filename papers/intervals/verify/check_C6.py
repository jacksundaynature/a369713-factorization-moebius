"""check_C6: the step |B| = 6 of Theorem 4.1 (Theorem C), following its proof.
For each of the 11 shapes B of degree 6 and each colour q of B, the coatom
{q, B/q} has lower interval V_{B/q} (|B/q| = 5).  By the base (check_mass8), V_{B/q}
is a lower interval with >= 2 non-unit blocks only if shape(B/q) = (4,1); every other
colour is of type (A), and at most one colour can be of type (A).  For the shapes
with exactly one colour q0 of type (A), every candidate xbar = {D, G} with
deg D = 2 and G = B/q0 (D on the colours of G and up to two new colours) is
compared exactly with V_B.  Also (sanity, not a proof): the two partition-number
inequalities used for |B| >= 7 in one colour, for 7 <= n <= 120.
"""
from common import Poset, canon, emit, fmt, iso_exists, intparts


def shape(b):
    return tuple(sorted((v for v in b if v), reverse=True))


report = {}
problems = []
for lam in intparts(6):
    B = tuple(sorted(lam, reverse=True))
    k = len(B)
    typeA = []
    for j in range(k):
        Bq = list(B)
        Bq[j] -= 1
        if shape(Bq) != (4, 1):
            typeA.append(j)
    entry = {"typeA_colours": len(typeA)}
    if len(typeA) >= 2:
        entry["excluded_by"] = "two colours of type (A)"
    elif len(typeA) == 0:
        problems.append(["no colour of type (A)", B])
    else:
        j0 = typeA[0]
        G = list(B)
        G[j0] -= 1
        G = tuple(G) + (0, 0)
        kk = k + 2
        cands = set()
        for i in range(kk):
            for l in range(i, kk):
                D = [0] * kk
                D[i] += 1
                D[l] += 1
                cands.add(canon((tuple(D), G)))
        pB = Poset((B,))
        same_size = []
        for c in sorted(cands):
            q = Poset(c)
            if len(q) == len(pB):
                same_size.append(fmt(c))
            if iso_exists(pB, q):
                problems.append(["isomorphic candidate", B, fmt(c)])
        entry.update({"candidates": len(cands), "equal_size_candidates": same_size,
                      "size_V_B": len(pB)})
    report[fmt((B,))] = entry


def partitions_upto(n):
    p = [1] + [0] * n
    for part in range(1, n + 1):
        for m in range(part, n + 1):
            p[m] += p[m - part]
    return p


p = partitions_upto(121)
ineq = all(p[n] != 2 * p[n - 1] - p[n - 3] and p[n] < 2 * p[n - 1] for n in range(7, 121))
expected_remaining = {"{u6}", "{u5v}", "{u4v2}", "{u4vw}"}
remaining = {k for k, v in report.items() if v["typeA_colours"] == 1}
ok = not problems and ineq and remaining == expected_remaining
emit("C6", ok, {"shapes": report, "remaining_shapes": sorted(remaining),
                "one_colour_inequalities_7_to_120": ineq, "problems": problems})
