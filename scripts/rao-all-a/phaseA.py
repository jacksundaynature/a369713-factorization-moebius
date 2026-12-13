"""Phase A: symbolic signature of every realizable coarse type (Cd, Cs) = (4, 6).
A finished symbolic run proves that the signature is the same for all realizations (Lemma O)."""
import sys, pickle, time
from multiprocessing import Pool
import gen, sym
import os, cfg
Cd, Cs = cfg.CD, cfg.CS
def work(item):
    pat, rep = item
    try:
        return pat, gen.signature(sym.sym_ctx(pat, sym.CS[pat[0]], Cd, Cs))
    except sym.Undetermined as e:
        return pat, ('UNDETERMINED', repr(e))
if __name__ == '__main__':
    lo, hi, nproc = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    reps = pickle.load(open(cfg.types_file(Cd, Cs), 'rb'))
    items = sorted(reps.items())[lo:hi]
    t = time.time(); os.makedirs(cfg.SIG, exist_ok=True)
    with Pool(nproc) as P:
        out = dict(P.imap_unordered(work, items, chunksize=4))
    pickle.dump(out, open(cfg.SIG + '/sig_%05d_%05d.pkl' % (lo, hi), 'wb'))
    und = sum(1 for v in out.values() if v[0] == 'UNDETERMINED')
    print('types', lo, hi, 'done', len(out), 'undetermined', und, 'time %.0f s' % (time.time() - t))
