"""Phase B: search for a finite-type RAO certificate (greatest-fixed-point style, optimistic DFS + repair).

Input: sigA2/*.pkl (coarse signatures), transC/*.pkl (transitions of fine types).
Output: cert_types.pkl = {'table': {(tau, F): order}, 'roots': [...]} where order is a tuple of atom
descriptors (tau's own coordinates) and F a frozenset of atom descriptors.
"""
import sys, glob, pickle, time, threading, collections
import sym, cfg

def load():
    sig = {}
    for f in glob.glob(cfg.SIG + '/*.pkl'): sig.update(pickle.load(open(f, 'rb')))
    trans = collections.defaultdict(lambda: None)
    tr = {}
    for f in glob.glob(cfg.TR + '/*.pkl'): tr.update(pickle.load(open(f, 'rb')))
    agg = {}
    for rho, (tau, data) in tr.items():
        if data == 'near_top': continue
        if data[0] == 'UNDETERMINED': raise SystemExit('undetermined fine type %r' % (rho,))
        S = sig[tau]
        assert tuple(d for d, *_ in data) == S[0], 'atom list mismatch'
        assert tuple(cv for d, cv, *_ in data) == S[1], 'cover list mismatch'
        if tau not in agg: agg[tau] = [set() for _ in data]
        for j, (d, cv, tp, trn) in enumerate(data): agg[tau][j].add((tp, trn))
    return sig, agg

def roots():
    return sorted(set(sym.pattern_of(3, 0, [0, 0, 0], a, cfg.CD, cfg.CS) for a in range(1, 4*cfg.CS)))

class Search:
    def __init__(self, sig, agg):
        self.sig, self.agg = sig, agg
        self.status = {}   # (tau,F) -> ('good', order) | ('bad',) | ('open',)
        self.pidx = {}
    def pairs(self, tau):
        if tau not in self.pidx:
            n = len(self.sig[tau][0]); idx = {}; c = 0
            for i in range(n):
                for j in range(n):
                    if i != j: idx[(i, j)] = c; c += 1
            self.pidx[tau] = idx
        return self.pidx[tau]
    def solve(self, tau, F):
        S = self.sig[tau]
        if S[0] == 'near_top': return True
        key = (tau, F)
        st = self.status.get(key)
        if st is not None: return st[0] != 'bad'
        self.status[key] = ('open',)
        p1, p2, p3, p4 = S
        n = len(p1)
        Fi = [i for i in range(n) if p1[i] in F]
        Ri = [i for i in range(n) if p1[i] not in F]
        idx = self.pairs(tau)
        order = []
        def Fset(j, prefix):
            return frozenset(t for t in range(len(p2[j])) if any(p3[i][j][t] for i in prefix))
        def ok(j, prefix):
            Fj = Fset(j, prefix)
            for i in prefix:
                for bools in p4[idx[(i, j)]]:
                    if not any(bools[t] for t in Fj): return False
            for tp, trn in self.agg[tau][j]:
                if not self.solve(tp, frozenset(trn[t] for t in Fj)): return False
            return True
        def bt(remF, remR):
            if not remF and not remR: return True
            pool = remF if remF else remR
            for j in pool:
                if ok(j, order):
                    order.append(j)
                    nF = [t for t in remF if t != j]; nR = [t for t in remR if t != j]
                    if bt(nF, nR): return True
                    order.pop()
            return False
        if bt(Fi, Ri):
            self.status[key] = ('good', tuple(p1[i] for i in order))
            return True
        self.status[key] = ('bad',)
        return False
    def children_ok(self, tau, F, ordr):
        p1, p2, p3, p4 = self.sig[tau]
        pos = [p1.index(d) for d in ordr]
        for m, j in enumerate(pos):
            Fj = frozenset(t for t in range(len(p2[j])) if any(p3[i][j][t] for i in pos[:m]))
            for tp, trn in self.agg[tau][j]:
                if self.sig[tp][0] == 'near_top': continue
                st = self.status.get((tp, frozenset(trn[t] for t in Fj)))
                if st is None or st[0] != 'good': return False
        return True

def main():
    t0 = time.time()
    sig, agg = load()
    print('coarse types', len(sig), 'with transitions', len(agg), 'load %.0f s' % (time.time() - t0))
    S = Search(sig, agg)
    R = roots()
    for rnd in range(50):
        res = [S.solve(r, frozenset()) for r in R]
        broken = [k for k, v in S.status.items() if v[0] == 'good' and not S.children_ok(k[0], k[1], v[1])]
        opn = [k for k, v in S.status.items() if v[0] == 'open']
        print('round', rnd, 'roots ok', all(res), 'entries', sum(1 for v in S.status.values() if v[0] == 'good'),
              'bad', sum(1 for v in S.status.values() if v[0] == 'bad'), 'broken', len(broken), 'open', len(opn),
              '%.0f s' % (time.time() - t0), flush=True)
        if not all(res): break
        if not broken and not opn: break
        for k in broken + opn: del S.status[k]
    table = {k: v[1] for k, v in S.status.items() if v[0] == 'good'}
    pickle.dump({'table': table, 'roots': R, 'Cd': cfg.CD, 'Cs': cfg.CS}, open(cfg.CERT, 'wb'))
    print('saved', len(table), 'entries')

if __name__ == '__main__':
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main); th.start(); th.join()
