"""Count reduced legal traces for thin cores (conjectured |w(P)| = T(P), sign (-1)^e).
Letters: Z_v (v>=3): lower one part v->v-1; D: delete a part 2 (runs of D = one letter).
Z_v, Z_w commute iff |v-w|>=2; D commutes with all but Z_3.
Trace <-> family of edge words on {v-1,v}. Reduced: consecutive Z_v's separated by Z_{v-1} or Z_{v+1}."""
from functools import lru_cache
from itertools import combinations
import sys

def edge_words(n_lo, n_hi, start_lo):
    """words with n_lo copies of 'L' (lower site letter) and n_hi of 'H'; ballot: #L <= start_lo + #H in prefixes.
    yields (word as tuple of 0/1 with 1=H)."""
    out = []
    def rec(w, l, h):
        if l == n_lo and h == n_hi:
            out.append(tuple(w)); return
        if l < n_lo and l + 1 <= start_lo + h:
            w.append(0); rec(w, l + 1, h); w.pop()
        if h < n_hi:
            w.append(1); rec(w, l, h + 1); w.pop()
    rec([], 0, 0)
    return out

def T(l):
    l = sorted(l)
    b = len(l)
    if b == 0:
        return 1
    L = max(l)
    n = {v: l.count(v) for v in range(2, L + 1)}
    alpha = {v: sum(1 for x in l if x >= v) for v in range(3, L + 1)}
    alpha[2] = b  # number of D letters
    # state: mask (tuple of bools) for gaps between consecutive Z_v that are NOT yet covered
    if L == 2:
        return 1  # only D's: a single run (one letter D^b) -> exactly one trace
    states = {tuple([True] * (alpha[L] - 1)): 1}
    for v in range(L, 2, -1):  # edge (v-1, v)
        new = {}
        for mask, cnt in states.items():
            for wd in edge_words(alpha[v - 1], alpha[v], n[v - 1]):
                # positions of H letters (Z_v) in wd; check coverage of uncovered gaps by an L letter between
                hpos = [i for i, c in enumerate(wd) if c == 1]
                ok = True
                for g, unc in enumerate(mask):
                    if unc:
                        if not any(wd[i] == 0 for i in range(hpos[g] + 1, hpos[g + 1])):
                            ok = False; break
                if not ok:
                    continue
                if v - 1 == 2:
                    nm = ()
                else:
                    lpos = [i for i, c in enumerate(wd) if c == 0]
                    nm = tuple(not any(wd[i] == 1 for i in range(lpos[g] + 1, lpos[g + 1])) for g in range(len(lpos) - 1))
                new[nm] = new.get(nm, 0) + cnt
        states = new
    return sum(states.values())

if __name__ == "__main__":
    from core import w, canon
    def parts(nn, k, maxp):
        if nn == 0: yield (); return
        if k == 0: return
        for p in range(min(nn, maxp), 0, -1):
            for r in parts(nn - p, k - 1, p): yield (p,) + r
    bad = 0; cnt = 0
    for b in range(1, 7):
        for e in range(0, 12 if b <= 3 else 11 - b):
            for pr in parts(e, b, e):
                l = [2 + p for p in pr] + [2] * (b - len(pr))
                M = w(canon([(x, 1) for x in l])); t = T(l)
                cnt += 1
                if M != (-1) ** e * t:
                    bad += 1; print("MISMATCH", l, M, t)
    print("compared", cnt, "thin cores; mismatches", bad)
