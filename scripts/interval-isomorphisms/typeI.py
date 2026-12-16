"""Type I ('monomial-induced') isomorphism search between [0,x] and [0,y]."""
from lib import *

def sig_table(P, Ms):
    s = {}
    for D in Ms:
        c = Counter(e.count(D) for e in P.elems if D in e)
        s[D] = (deg(D), tuple(sorted(c.items())))
    return s

def find_psi(x, y, P=None, Q=None, want_all=False):
    P = P or lower_pos(x); Q = Q or lower_pos(y)
    if P.n != Q.n: return None
    Mx = sorted({m for e in P.elems for m in e}, key=lambda m: (-deg(m), m))
    My = sorted({m for e in Q.elems for m in e}, key=lambda m: (-deg(m), m))
    if len(Mx) != len(My): return None
    sx, sy = sig_table(P, Mx), sig_table(Q, My)
    if sorted(sx.values()) != sorted(sy.values()): return None
    Qset = {e: i for i, e in enumerate(Q.elems)}
    res = []
    psi = {}; used = set()
    def full_check():
        img = []
        for e in P.elems:
            f = tuple(sorted(psi[m] for m in e))
            if f not in Qset: return False
            img.append(Qset[f])
        if len(set(img)) != P.n: return False
        for i in range(P.n):
            for j in range(P.n):
                if P.L[i][j] != Q.L[img[i]][img[j]]: return False
        return True
    def rec(k):
        if k == len(Mx):
            if full_check():
                res.append(dict(psi)); return not want_all
            return False
        D = Mx[k]
        for E in My:
            if E in used or sy[E] != sx[D]: continue
            ok = all(le(D, D2) == le(E, psi[D2]) and le(D2, D) == le(psi[D2], E) for D2 in psi)
            if not ok: continue
            psi[D] = E; used.add(E)
            if rec(k + 1): return True
            del psi[D]; used.discard(E)
        return False
    rec(0)
    if want_all: return res
    return res[0] if res else None
