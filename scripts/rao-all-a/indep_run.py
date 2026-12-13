"""Re-run Lemma O / Lemma T symbolically with indep.py and compare with the stored data.
usage: indep_run.py sig LO HI NPROC   (coarse types, compare with sigA2/)
       indep_run.py tr  LO HI NPROC   (fine types, compare with transC/)"""
import sys, glob, pickle, time
from multiprocessing import Pool
import indep
CD, CS = 4, 6
mode, lo, hi, nproc = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])

def work_sig(typ):
    try:
        r, s = indep.sym_state(typ, CD, CS)
        return typ, indep.signature(indep.State(r, indep.BLUES[typ[0]], typ[1], s))
    except indep.Undecided as e:
        return typ, ('UNDECIDED', repr(e))

def work_tr(item):
    typ, (rep_r, rep_s) = item
    tau = indep.type_of(typ[0], typ[1], rep_r, rep_s, CD, CS)
    try:
        r, s = indep.sym_state(typ, CD + 2, CS + 2)
        return typ, (tau, indep.transitions(indep.State(r, indep.BLUES[typ[0]], typ[1], s), CD, CS))
    except indep.Undecided as e:
        return typ, (tau, ('UNDECIDED', repr(e)))

if __name__ == '__main__':
    t0 = time.time()
    if mode == 'sig':
        types = sorted(pickle.load(open('types_4_6.pkl', 'rb')))[lo:hi]
        ref = {}
        for f in glob.glob('sigA2/*.pkl'): ref.update(pickle.load(open(f, 'rb')))
        with Pool(nproc) as P: res = dict(P.imap_unordered(work_sig, types, chunksize=4))
    else:
        reps = pickle.load(open('types_6_8.pkl', 'rb'))
        items = sorted(reps.items())[lo:hi]
        ref = {}
        for f in glob.glob('transC/*.pkl'): ref.update(pickle.load(open(f, 'rb')))
        with Pool(nproc) as P: res = dict(P.imap_unordered(work_tr, items, chunksize=8))
    und = sum(1 for v in res.values() if 'UNDECIDED' in repr(v)[:40])
    diff = [k for k, v in res.items() if v != ref[k]]
    print(mode, lo, hi, 'checked', len(res), 'undecided', und, 'differ from stored', len(diff), '%.0f s' % (time.time() - t0), flush=True)
    for k in diff[:3]: print('  DIFF', k, repr(res[k])[:300], '| stored', repr(ref[k])[:300])
