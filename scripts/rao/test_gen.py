"""(1) generic concrete code vs ground truth (rao.build covers, smodel.leq, Lemma U) for all x in S_a;
(2) symbolic signature (pattern oracle) vs concrete signature on random states."""
import sys, random, itertools, smodel, gen, sym
from rao import build
mode = sys.argv[1]
if mode == 'truth':
    a = int(sys.argv[2])
    E, rk, up, cov = build(a)
    bad = 0; npair = 0
    for x in E:
        ctx = gen.ctx_of(x, a)
        mv = gen.moves(ctx, gen.base_rel(ctx))
        got = sorted(gen.to_smodel(vb, f) for d, r, vb, f in mv)
        if got != sorted(cov[x]): bad += 1; print('moves', smodel.name(x))
        for (d1, r1, vb1, f1), (d2, r2, vb2, f2) in itertools.permutations(mv, 2):
            u, v = gen.to_smodel(vb1, f1), gen.to_smodel(vb2, f2)
            if gen.leq(vb1, f1, vb2, f2) != smodel.leq(u, v): bad += 1; print('leq', u, v)
            cand = [gen.to_smodel(vb, f) for vb, f in gen.candidates(ctx, r1, r2).values()]
            npair += 1
            for c in cand:
                if c not in up[u] & up[v]: bad += 1; print('cand not ub')
            for y in up[u] & up[v]:
                if not any(y == c or y in up[c] for c in cand): bad += 1; print('uncovered')
    # leq on random pairs of elements
    for t in range(3000):
        x, y = random.choice(E), random.choice(E)
        if gen.leq(list(x[0]), x[1], list(y[0]), y[1]) != smodel.leq(x, y): bad += 1
    print('a', a, 'elements', len(E), 'atom pairs', npair, 'errors', bad)
else:
    Cd, Cs, N, seed = map(int, sys.argv[2:6]); random.seed(seed)
    und = agree = dis = 0
    for t in range(N):
        k = random.choice([3, 3, 3, 2, 1]); fx = random.randint(0, 1)
        big = random.choice([3, 10, 40])
        if k == 3: r = sorted(random.randint(0, big) for _ in range(3))
        else: r = [random.randint(0, big) for _ in range(k)]
        s = random.choice([random.randint(0, 5), random.randint(0, 60)])
        cs = sym.CS[k]
        x = (tuple(sorted(zip(r, cs))), fx)
        a = sum(r) + 2*fx + s
        if not gen.in_S(([], cs, fx, s) if False else (r, cs, fx, s), list(zip(r, cs)), fx): continue
        conc = gen.signature((r, cs, fx, s))
        pat = sym.pattern_of(k, fx, r, s, Cd, Cs)
        try:
            sg = gen.signature(sym.sym_ctx(pat, cs, Cd, Cs))
        except sym.Undetermined as ex:
            und += 1
            if und <= 5: print('UNDET', smodel.name(x), 'a', a, ex)
            continue
        if sg == conc: agree += 1
        else: dis += 1; print('DISAGREE', smodel.name(x), a)
    print('Cd', Cd, 'Cs', Cs, 'agree', agree, 'disagree', dis, 'undetermined', und)
