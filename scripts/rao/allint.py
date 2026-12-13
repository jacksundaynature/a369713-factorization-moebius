"""Test Cohen-Macaulayness of ALL intervals [x,y] of S_{a,3} over GF(p), via relative Whitney complexes."""
import sys, numpy as np, smodel
from whitney import nullspace_mod, rank_mod

def run(a, p, verbose=False):
    E = smodel.elements(a)
    rk = {x: smodel.rank(x, a) for x in E}
    E.sort(key=lambda x: (rk[x], x))
    below = {x: [y for y in E if rk[y] == rk[x]-1 and smodel.leq(y, x)] for x in E}
    bad = []
    for x0 in E:
        up = [y for y in E if smodel.leq(x0, y)]
        upset = set(up)
        K = {}
        def dimK(y): return K[y][2].shape[1]
        for y in up:
            if y == x0: K[y] = ([], {}, np.ones((1,1), dtype=np.int64)); continue
            covs = [v for v in below[y] if v in upset]
            off = {}; o = 0
            for v in covs: off[v] = o; o += dimK(v)
            if rk[y] == rk[x0]+1:
                K[y] = (covs, off, np.ones((1,1), dtype=np.int64)); continue
            tg = sorted({u for v in covs for u in below[v] if u in upset}, key=lambda t:(rk[t],t))
            toff = {}; oo = 0
            for u in tg: toff[u] = oo; oo += dimK(u)
            M = np.zeros((oo, o), dtype=np.int64)
            for v in covs:
                cv, offv, Nv = K[v]
                for u in below[v]:
                    if u in offv:
                        P = Nv[offv[u]:offv[u]+dimK(u), :]
                        M[toff[u]:toff[u]+P.shape[0], off[v]:off[v]+P.shape[1]] = P
            K[y] = (covs, off, nullspace_mod(M, p))
        # exactness check for each y: relative Whitney complex on [x0, y)
        for y in up:
            R = rk[y]-rk[x0]
            if R < 2: continue
            elts = [z for z in up if rk[z] < rk[y] and smodel.leq(z, y)]
            Cj = {}
            for z in elts: Cj.setdefault(rk[z]-rk[x0], []).append(z)
            offs = {}
            for j, zs in Cj.items():
                o = 0
                for z in zs: offs[z] = o; o += dimK(z)
                offs[('d', j)] = o
            ranks = {}
            for j in range(1, R):
                M = np.zeros((offs[('d', j-1)], offs[('d', j)]), dtype=np.int64)
                for w in Cj.get(j, []):
                    cw, offw, Nw = K[w]
                    for u in below[w]:
                        if u in offw:
                            P = Nw[offw[u]:offw[u]+dimK(u), :]
                            M[offs[u]:offs[u]+P.shape[0], offs[w]:offs[w]+P.shape[1]] = P
                ranks[j] = rank_mod(M, p)
            hom = {}
            for j in range(0, R):
                h = offs[('d', j)] - ranks.get(j, 0) - ranks.get(j+1, 0)
                if h: hom[j] = h
            exp = {R-1: dimK(y)} if dimK(y) else {}
            if hom != exp:
                bad.append((smodel.name(x0), smodel.name(y), hom, dimK(y)))
    return bad

if __name__ == '__main__':
    a = int(sys.argv[1]); p = int(sys.argv[2])
    bad = run(a, p)
    print('a', a, 'p', p, 'non-CM intervals', len(bad))
    for b in bad[:30]: print(b)
