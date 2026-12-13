"""Type-level verifier of cert_types.pkl, written separately from the search (phaseB.py).
Checks, using only the proof data sigA2/*.pkl (symbolic signatures, Lemma O) and transC/*.pkl
(symbolic transitions of all realizable fine types):
  (T0) every realizable coarse type has a signature, every realizable fine type has transition data, no
       Undetermined anywhere, and the atom/cover lists of transitions agree with the signatures;
  (T1) each table entry: order = permutation of the atoms with F first;
  (T2) axiom (ii) at type level, through the Lemma-U candidates recorded in the signature;
  (T3) closure: for every fine type refining the entry's type and every atom j, the child entry
       (tau'_j, translated F_j) is in the table or is near the top;
  (T4) roots: (type of the bottom of S_{a,3}, {}) is in the table for every a >= 1 (types are
       constant for a >= Cs, checked for a = 1..3*Cs).
"""
import glob, pickle, collections
import sym, types_enum, cfg

cert = pickle.load(open(cfg.CERT, 'rb'))
table, Cd, Cs = cert['table'], cert['Cd'], cert['Cs']
sig = {}
for f in sorted(glob.glob(cfg.SIG + '/*.pkl')): sig.update(pickle.load(open(f, 'rb')))
tr = {}
for f in sorted(glob.glob(cfg.TR + '/*.pkl')): tr.update(pickle.load(open(f, 'rb')))

coarse = types_enum.enum(Cd, Cs, cfg.BOX); fine = types_enum.enum(Cd + 2, Cs + 2, cfg.BOX)
print('type enumeration box multiplier', cfg.BOX)
assert set(coarse) == set(sig), 'signatures missing'
assert set(fine) == set(tr), 'transition data missing'
for v in sig.values(): assert v[0] != 'UNDETERMINED'
kids = collections.defaultdict(set)   # (tau, j) -> set of (child type, translation)
for rho, (tau, data) in tr.items():
    assert tau == sym.pattern_of(rho[0], rho[1], *fine[rho], Cd, Cs)
    assert tau in sig
    if data == 'near_top':
        assert sig[tau] == ('near_top',); continue
    assert data[0] != 'UNDETERMINED'
    p1, p2 = sig[tau][0], sig[tau][1]
    assert len(data) == len(p1)
    for j, (d, cv, tp, trn) in enumerate(data):
        assert d == p1[j] and cv == p2[j] and len(trn) == len(cv)
        assert tp in sig
        kids[(tau, j)].add((tp, trn))
print('T0 ok: coarse types', len(sig), 'fine types', len(tr))

nchild = 0
for (tau, F), order in table.items():
    S = sig[tau]
    assert S[0] != 'near_top'
    p1, p2, p3, p4 = S
    n = len(p1)
    assert sorted(order) == sorted(p1) and len(set(order)) == n, 'T1 permutation'
    assert set(order[:len(F)]) == set(F), 'T1 F first'
    pos = [p1.index(d) for d in order]
    pidx = {}
    for i in range(n):
        for j in range(n):
            if i != j: pidx[(i, j)] = len(pidx)
    for m, j in enumerate(pos):
        prefix = pos[:m]
        Fj = [t for t in range(len(p2[j])) if any(p3[i][j][t] for i in prefix)]
        for i in prefix:
            for bools in p4[pidx[(i, j)]]:
                assert any(bools[t] for t in Fj), 'T2 axiom (ii)'
        for tp, trn in kids[(tau, j)]:
            nchild += 1
            if sig[tp] == ('near_top',): continue
            assert (tp, frozenset(trn[t] for t in Fj)) in table, 'T3 closure'
print('T1-T3 ok: entries', len(table), 'child links checked', nchild)

for a in range(1, 3*Cs + 1):
    tau = sym.pattern_of(3, 0, [0, 0, 0], a, Cd, Cs)
    assert sig[tau] == ('near_top',) or (tau, frozenset()) in table, 'T4 root a=%d' % a
print('T4 ok: roots for a = 1..%d (the bottom type is constant for a >= %d)' % (3*Cs, Cs))
print('CERTIFICATE VERIFIED')
