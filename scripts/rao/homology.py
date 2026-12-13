"""Reduced homology of the order complex of a finite poset, over GF(p), by sparse elimination."""
import sys

def chains(elems, up):
    """all chains (as tuples) in the subposet with element set elems (indices), up = strict-up sets"""
    S = set(elems)
    out = []
    def rec(ch):
        out.append(tuple(ch))
        for j in up[ch[-1]]:
            if j in S: ch.append(j); rec(ch); ch.pop()
    for e in elems: rec([e])
    return out

def rank_mod_p(rows, p):
    """rows: list of dict col->val. returns rank over GF(p)"""
    pivots = {}
    r = 0
    for row in rows:
        row = {c: v % p for c, v in row.items() if v % p}
        while row:
            c = min(row)
            if c in pivots:
                prow = pivots[c]
                f = row[c]
                for cc, vv in prow.items():
                    nv = (row.get(cc, 0) - f*vv) % p
                    if nv: row[cc] = nv
                    else: row.pop(cc, None)
            else:
                inv = pow(row[c], p-2, p)
                row = {cc: vv*inv % p for cc, vv in row.items()}
                pivots[c] = row; r += 1; break
    return r

def reduced_betti(elems, up, p, maxdim=None):
    ch = chains(elems, up)
    bydim = {}
    for c in ch: bydim.setdefault(len(c)-1, []).append(c)
    if not ch: return {-1: 1}
    D = max(bydim)
    index = {d: {c: i for i, c in enumerate(bydim[d])} for d in bydim}
    ranks = {}
    # boundary d -> d-1, plus augmentation 0 -> -1
    for d in range(0, D+1):
        rows = []
        for c in bydim[d]:
            if d == 0:
                rows.append({0: 1})
            else:
                row = {}
                for i in range(len(c)):
                    f = c[:i]+c[i+1:]
                    row[index[d-1][f]] = (-1)**i
                rows.append(row)
        ranks[d] = rank_mod_p(rows, p)
    betti = {}
    dims = {d: len(bydim[d]) for d in bydim}
    dims[-1] = 1
    for d in range(-1, D+1):
        bd = ranks.get(d, 0)          # rank of boundary out of degree d
        bin_ = ranks.get(d+1, 0)      # rank of boundary into degree d
        b = dims[d] - bd - bin_
        if b: betti[d] = b
    return betti
