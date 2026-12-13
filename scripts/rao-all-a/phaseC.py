"""Phase C: transitions.  For every realizable FINE type rho (level (6, 8)), symbolically (fine oracle):
  - the coarse type tau of rho (level (4, 6)),
  - the atoms of x and their covers (descriptor lists),
  - for each atom j: the coarse type tau'_j of the child a_j (as a state of its own, slots re-canonicalized)
    and the translation of the covers of a_j (parent-relative descriptors) to the child's own descriptors.
A finished symbolic run shows these data are the same for all realizations of rho."""
import sys, pickle, time
from multiprocessing import Pool
import gen, sym
import os, cfg
CD, CS = cfg.CD, cfg.CS      # coarse
FD, FS = cfg.FD, cfg.FS      # fine

def sym_trunc(L, C):
    if not isinstance(L, sym.Lin): return sym.trunc(L, C)
    lo, hi = L.O.bounds(L._basis(), L.k0)
    if lo is not None and lo >= C: return C
    if hi is not None and hi <= -C: return -C
    if lo is not None and hi is not None and lo == hi: return lo
    raise sym.Undetermined(('trunc', L, C, lo, hi))

def child_ctx(ctx, vb, f):
    r, c, fx, s = ctx
    if len(vb) == 3:
        sl = list(vb)
        # insertion sort with oracle comparisons (stable)
        for i in range(1, 3):
            j = i
            while j > 0 and sl[j - 1][0] > sl[j][0]:
                sl[j - 1], sl[j] = sl[j], sl[j - 1]; j -= 1
    elif len(vb) == 2:
        sl = [b for b in vb if b[1] == 2] + [b for b in vb if b[1] == 1]
    else:
        sl = list(vb)
    s2 = -gen.weight_excess(ctx, vb, f)   # a - w(child)
    return ([v for v, b in sl], [b for v, b in sl], f, s2)

def child_pattern(cctx):
    r, c, f, s = cctx
    k = len(r)
    if k == 3: bp = (r[0], r[1] - r[0], r[2] - r[1], s)
    else: bp = tuple(r) + (s,)
    obs = []
    for vec, kind in sym.FORMS[k]:
        v = 0
        for co, b in zip(vec, bp):
            if co: v = b*co + v
        obs.append(sym_trunc(v, CD if kind == 'd' else CS))
    return (k, f, tuple(obs))

def work(item):
    pat, (r, s) = item
    k, fx, _ = pat
    tau = sym.pattern_of(k, fx, r, s, CD, CS)
    try:
        ctx = sym.sym_ctx(pat, sym.CS[k], FD, FS)
        rr, cc, ffx, ss = ctx
        if (s + fx + k - 1) <= 2:
            return pat, (tau, 'near_top')
        atoms = gen.moves(ctx, gen.base_rel(ctx))
        out = []
        for d, rel, vb, f in atoms:
            covs = gen.moves(ctx, rel)
            cc_ = child_ctx(ctx, vb, f)
            tp = child_pattern(cc_)
            own = gen.moves(cc_, gen.base_rel(cc_))
            tr = []
            for d2, r2, vb2, f2 in covs:
                m = [d3 for d3, r3, vb3, f3 in own if gen.same(vb2, f2, vb3, f3)]
                assert len(m) == 1
                tr.append(m[0])
            out.append((d, tuple(d2 for d2, r2, vb2, f2 in covs), tp, tuple(tr)))
        return pat, (tau, tuple(out))
    except sym.Undetermined as e:
        return pat, (tau, ('UNDETERMINED', repr(e)))

if __name__ == '__main__':
    lo, hi, nproc = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    reps = pickle.load(open(cfg.types_file(FD, FS), 'rb'))
    items = sorted(reps.items())[lo:hi]
    t = time.time(); os.makedirs(cfg.TR, exist_ok=True)
    with Pool(nproc) as P:
        out = dict(P.imap_unordered(work, items, chunksize=8))
    pickle.dump(out, open(cfg.TR + '/tr_%05d_%05d.pkl' % (lo, hi), 'wb'))
    und = sum(1 for v in out.values() if isinstance(v[1], tuple) and v[1] and v[1][0] == 'UNDETERMINED')
    print('fine types', lo, hi, 'done', len(out), 'undetermined', und, 'time %.0f s' % (time.time() - t))
