"""Whitney complex of lower intervals of S_{a,3} over GF(p).
K(x) = top reduced homology of the open interval (0^, x), computed recursively as
K(x) = ker( (+)_{v covered by x} K(v) --sum of projections--> (+)_{u, rk x - 2} K(u) ).
This identity holds over any ring with no CM hypothesis (see NOTES.md, section 1.3).
"""
import numpy as np, sys
import smodel

def rref_mod(M, p):
    M = M.copy() % p
    rows, cols = M.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        i = r + nz[0]
        if i != r: M[[r, i]] = M[[i, r]]
        inv = pow(int(M[r, c]), p-2, p)
        M[r] = (M[r] * inv) % p
        others = np.nonzero(M[:, c])[0]
        for i2 in others:
            if i2 != r:
                M[i2] = (M[i2] - M[i2, c] * M[r]) % p
        piv.append(c); r += 1
    return M[:r], piv

def nullspace_mod(M, p):
    rows, cols = M.shape
    if rows == 0: return np.eye(cols, dtype=np.int64)
    R, piv = rref_mod(M, p)
    free = [c for c in range(cols) if c not in set(piv)]
    N = np.zeros((cols, len(free)), dtype=np.int64)
    for j, fcol in enumerate(free):
        N[fcol, j] = 1
        for i, pc in enumerate(piv):
            N[pc, j] = (-R[i, fcol]) % p
    return N

def rank_mod(M, p):
    if M.size == 0: return 0
    return len(rref_mod(M, p)[1])

class Whitney:
    def __init__(self, a, p):
        self.a, self.p = a, p
        E = smodel.elements(a)
        self.rk = {x: smodel.rank(x, a) for x in E}
        E.sort(key=lambda x: (self.rk[x], x))
        self.E = E
        byrank = {}
        for x in E: byrank.setdefault(self.rk[x], []).append(x)
        self.byrank = byrank
        self.below = {x: [y for y in byrank.get(self.rk[x]-1, []) if smodel.leq(y, x)] for x in E}
        self.K = {}     # x -> (list of covers, offsets, basis matrix N (dimcoords x dimK))
        for x in E: self.compute(x)

    def dimK(self, x): return self.K[x][2].shape[1]

    def proj(self, v, u):
        """residue K(v) -> K(u) for u covered by v: rows of v's basis at u's block"""
        covs, off, N = self.K[v]
        if u not in off: return None
        o = off[u]; d = self.dimK(u)
        return N[o:o+d, :]

    def compute(self, x):
        p = self.p
        if self.rk[x] == 0:
            self.K[x] = ([], {}, np.ones((1, 1), dtype=np.int64)); return
        covs = self.below[x]
        off = {}; o = 0
        for v in covs: off[v] = o; o += self.dimK(v)
        dimsrc = o
        if self.rk[x] == 1:
            self.K[x] = (covs, off, np.ones((1, 1), dtype=np.int64)); return
        # targets: elements of rank rk-2 below some cover
        tg = sorted({u for v in covs for u in self.below[v]}, key=lambda t: (self.rk[t], t))
        toff = {}; o = 0
        for u in tg: toff[u] = o; o += self.dimK(u)
        M = np.zeros((o, dimsrc), dtype=np.int64)
        for v in covs:
            for u in self.below[v]:
                P = self.proj(v, u)
                M[toff[u]:toff[u]+P.shape[0], off[v]:off[v]+P.shape[1]] = P
        N = nullspace_mod(M, p)
        self.K[x] = (covs, off, N)

    def complex_below(self, x):
        """ranks of the Whitney complex differentials on the closed-below-x part (elements < x incl. 0^).
        returns list of (j, dim C_j, homology dim) ; homology at C_{R-1} equals dim K(x) if correct"""
        p = self.p
        R = self.rk[x]
        elts = [y for y in self.E if self.rk[y] < R and smodel.leq(y, x)]
        Cj = {}
        for y in elts: Cj.setdefault(self.rk[y], []).append(y)
        offs = {}
        for j, ys in Cj.items():
            o = 0
            for y in ys: offs[y] = o; o += self.dimK(y)
            offs[('dim', j)] = o
        ranks = {}
        for j in range(1, R):
            M = np.zeros((offs[('dim', j-1)], offs[('dim', j)]), dtype=np.int64)
            for w in Cj.get(j, []):
                for u in self.below[w]:
                    P = self.proj(w, u)
                    M[offs[u]:offs[u]+P.shape[0], offs[w]:offs[w]+P.shape[1]] = P
            ranks[j] = rank_mod(M, p)
        hom = {}
        for j in range(0, R):
            h = offs[('dim', j)] - ranks.get(j, 0) - ranks.get(j+1, 0)
            if h: hom[j] = h
        return hom
