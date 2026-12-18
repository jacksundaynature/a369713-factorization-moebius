"""REF281: lifting of interval automorphisms to diagrams Q: D -> [W,y].
Own code on top of qd.py (REF280 builder: realizations, D, packing order, interval by merging,
evaluation map, exact colour-refinement + backtracking isomorphism).
Standard library only."""
import sys, time
sys.path.insert(0, '.')
from qd import *
from collections import Counter, defaultdict
from itertools import combinations_with_replacement

def all_isos(G1, G2, cap=None):
    res = []
    c1, c2 = joint_refine(G1, list(G1.cols), G2, list(G2.cols))
    if c1 is None:
        return res
    class Stop(Exception): pass
    def rec(c1, c2, d):
        C = Counter(c1)
        if all(v == 1 for v in C.values()):
            pos = {c: i for i, c in enumerate(c2)}
            m = [pos[c] for c in c1]
            if all((m[a], m[b]) in G2.E for a, b in G1.E):
                res.append(m)
                if cap and len(res) >= cap:
                    raise Stop
            return
        t = min((k for k, v in C.items() if v > 1), key=lambda k: (C[k], k))
        v = next(i for i in range(G1.n) if c1[i] == t)
        nc = hash(('ind', d, t))
        for w in range(G2.n):
            if c2[w] != t:
                continue
            e1 = list(c1); e2 = list(c2); e1[v] = nc; e2[w] = nc
            f1, f2 = joint_refine(G1, e1, G2, e2)
            if f1 is not None:
                rec(f1, f2, d + 1)
    try:
        rec(c1, c2, 0)
    except Stop:
        pass
    return res

def over_identity_count(p):
    """number of automorphisms of the diagram that are the identity on the interval (Thm 5: should be 1)"""
    nD, nI = len(p.D), len(p.I)
    cols = [0] * nD + [1 + i for i in range(nI)]
    G = p.diagram_graph(); G.cols = cols
    return len(all_isos(G, G))

def lift_data(p):
    """Aut(P) list, Aut(Q) list (as graph maps), image of Aut(Q) in Aut(P)"""
    nD = len(p.D); nI = len(p.I)
    AP = all_isos(p.interval_graph(), p.interval_graph())
    AQ = all_isos(p.diagram_graph(), p.diagram_graph())
    img = [tuple(m[nD + i] - nD for i in range(nI)) for m in AQ]
    return AP, AQ, img

def downset_I(p):
    n = len(p.I); lower = defaultdict(list)
    for a, b in p.Icov:
        lower[b].append(a)
    rk = [len(p.W) - len(Z) for Z in p.I]
    order = sorted(range(n), key=lambda i: rk[i])
    down = [0] * n
    for i in order:
        s = 1 << i
        for a in lower[i]:
            s |= down[a]
        down[i] = s
    return down, rk

DELTA = None
def delta_graph():
    global DELTA
    if DELTA is None:
        DELTA = Pair([1, 3, 3, 3, 5], [6, 9]).build().interval_graph()
    return DELTA

def sub_interval_graph(p, mask):
    idx = [i for i in range(len(p.I)) if mask >> i & 1]
    pos = {v: k for k, v in enumerate(idx)}
    E = [(pos[a], pos[b]) for a, b in p.Icov if a in pos and b in pos]
    return Graph(len(idx), [0] * len(idx), E)

def marks(p):
    """dict z -> delta(z) (interval indices) for rank-3 z whose lower interval is of type Delta."""
    down, rk = downset_I(p)
    fib = defaultdict(list)
    for i, z in enumerate(p.pi):
        fib[z].append(i)
    rkD = [rank_f(f) for f in p.D]
    res = {}
    for z in range(len(p.I)):
        if rk[z] != 3 or len(fib[z]) != 2:
            continue
        mask = down[z]
        if bin(mask).count('1') != 11:
            continue
        if iso(sub_interval_graph(p, mask), delta_graph()) is None:
            continue
        br = []
        for R in fib[z]:
            b = p.Dbelow[R]
            br.append([i for i in range(len(p.D)) if b >> i & 1] + [R])
        br.sort(key=len)
        assert [len(x) for x in br] == [6, 10], [len(x) for x in br]
        small = br[0]
        atoms = [i for i in small if rkD[i] == 1]
        co = [i for i in small if rkD[i] == 2]
        cnt = {a: sum(1 for c in co if p.Dbelow[c] >> a & 1) for a in atoms}
        one = [a for a in atoms if cnt[a] == 1]
        assert len(atoms) == 2 and len(one) == 1 and sorted(cnt.values()) == [1, 2], cnt
        res[z] = p.pi[one[0]]
    return res

def partitions_k(cnt, k):
    out = set()
    def rec(rem, k, acc):
        tot = sum(rem.values())
        if k == 0:
            if tot == 0: out.add(tuple(sorted(acc)))
            return
        if tot < 2 * k: return
        m = min(rem); rest = msub(rem, (m,))
        for s in submultisets(rest, 1):
            if tot - 1 - len(s) < 2 * (k - 1): continue
            if k == 1 and len(s) != tot - 1: continue
            rec(msub(rem, (m,) + s), k - 1, acc + [m + sum(s)])
    rec(cnt, k, [])
    return out

def enumerate_pairs(R, V, NS):
    pairs = []
    for n in NS:
        k = n - R
        if k < 1 or n > 2 * R: continue
        for W in combinations_with_replacement(range(1, V + 1), n):
            Ws = set(W)
            for y in partitions_k(Counter(W), k):
                if Ws & set(y): continue
                p = Pair(W, y)
                if p.sumfree() and p.reduced():
                    pairs.append(p)
    return pairs
