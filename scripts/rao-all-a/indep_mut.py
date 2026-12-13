"""Sensitivity of the indep-vs-stored comparison: break indep.py in two ways and count differences
on coarse types 7000..7400 (nonterminal-rich slice)."""
import glob, pickle, sys
import indep
which = sys.argv[1]
if which == 'noretain':      # Lemma U construction without the (1,1,1) raising
    indep.valid_minimal = lambda l, shape: [[l[0] + 1 if l[0] == 0 else l[0]]] if shape == (3,) else [list(l)]
elif which == 'noflagrule':  # order without flag absorption
    orig = indep.leq
    def leq2(X, Y): return orig((X[0], 0), (Y[0], 0)) if X[1] >= Y[1] else orig(X, Y)
    indep.leq = leq2
elif which == 'noabsorb':    # candidates without flag-to-block destinations
    src = open('indep.py').read().replace("du_opts = [None] if fu == 0 else ((['flag'] if fy == 1 else []) + list(range(len(shape))))", "du_opts = [None] if fu == 0 else (['flag'] if fy == 1 else [])")
    exec(compile(src, 'indep_mut_noabsorb', 'exec'), indep.__dict__)
ref = {}
for f in glob.glob('sigA2/*.pkl'): ref.update(pickle.load(open(f, 'rb')))
types = sorted(pickle.load(open('types_4_6.pkl', 'rb')))[7000:7400]
d = u = 0
for t in types:
    r, s = indep.sym_state(t, 4, 6)
    try: sg = indep.signature(indep.State(r, indep.BLUES[t[0]], t[1], s))
    except indep.Undecided: u += 1; continue
    if sg != ref[t]: d += 1
print(which, 'types', len(types), 'differ', d, 'undecided', u)
