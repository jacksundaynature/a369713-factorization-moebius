"""core.py + colour-permutation normalisation of cache keys (w is invariant
under permuting colours). The normalised key is itself a colour-permuted copy
of P, so correctness does not depend on the normal form being canonical."""
import core

def normal(P):
    d = len(P[0])
    cols = [tuple(sorted(v[i] for v in P)) for i in range(d)]
    perm = sorted(range(d), key=lambda i: (cols[i], tuple(v[i] for v in P)), reverse=True)
    return tuple(sorted(tuple(v[i] for i in perm) for v in P))

class Solver2(core.Solver):
    def W(self, P):
        if not P:
            return 1
        K = normal(P)
        if K in self.w:
            return self.w[K]
        tot = 0
        for (Q, S) in self.predecessors(K):
            if Q == K and not S:
                continue
            val = self.W(Q)
            if val:
                tot += -val if len(S) % 2 else val
        self.w[K] = -tot
        return -tot

def total_mu(lam):
    lam = tuple(sorted(lam, reverse=True))
    if sum(lam) <= 2 or sum(1 for x in lam if x) == 1:
        return core.total_mu(lam)
    return Solver2(len(lam)).W((lam,))
