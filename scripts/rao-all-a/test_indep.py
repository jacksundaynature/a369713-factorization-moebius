"""Ground-truth tests of indep.py (concrete mode) against the brute-force multiset-partition order
of poset.py, and symbolic-vs-concrete agreement of indep.py on random states."""
import sys, random, itertools
import indep
from poset import multiset_partitions, leq_V, in_S as in_S_V

def to_V(el, a):
    B, f = el
    blocks = [tuple(b) for b in B] + [(2, 0)]*f
    return tuple(sorted(blocks + [(1, 0)]*(a - sum(r for r, c in B) - 2*f)))

def from_V(x):
    B = sorted((r, c) for r, c in x if c >= 1)
    f = sum(1 for r, c in x if (r, c) == (2, 0))
    return (B, f)

def state_of(el, a):
    B, f = el
    if len(B) == 3: sl = sorted(B)
    elif len(B) == 2: sl = [b for b in B if b[1] == 2] + [b for b in B if b[1] == 1]
    else: sl = list(B)
    return indep.State([r for r, c in sl], [c for r, c in sl], f, a - sum(r for r, c in B) - 2*f)

if sys.argv[1] == 'truth':
    a = int(sys.argv[2])
    E = [x for x in multiset_partitions(a, 3) if in_S_V(x)]
    up = {x: set(y for y in E if y != x and leq_V(x, y)) for x in E}
    rk = {x: a + 3 - len(x) for x in E}
    cov = {x: set(y for y in up[x] if not any(y in up[z] for z in up[x])) for x in E}  # transitive reduction
    err = npairs = 0
    for x in E:
        st = state_of(from_V(x), a)
        mv = [to_V(el, a) for d, rl, el in st.moves(st.base())]
        if sorted(mv) != sorted(cov[x]) or len(set(mv)) != len(mv): err += 1; print('moves', x)
        for (d1, r1, u), (d2, r2, v) in itertools.permutations(st.moves(st.base()), 2):
            npairs += 1
            U, Vv = to_V(u, a), to_V(v, a)
            C = [to_V(c, a) for c in indep.candidates(u, v, a)]
            for c in C:
                if c not in up[U] & up[Vv]: err += 1; print('candidate not an upper bound')
            for y in up[U] & up[Vv]:
                if not any(y == c or y in up[c] for c in C): err += 1; print('uncovered upper bound')
    for x in E:
        for y in E:
            if indep.leq(from_V(x), from_V(y)) != (x == y or y in up[x]): err += 1
    print('a', a, 'elements', len(E), 'atom pairs', npairs, 'errors', err)
else:
    Cd, Cs, N, seed = map(int, sys.argv[2:6]); random.seed(seed)
    ok = bad = und = 0
    for t in range(N):
        k = random.choice([3, 3, 3, 2, 1]); f = random.randint(0, 1); big = random.choice([3, 10, 40])
        r = sorted(random.randint(0, big) for _ in range(k)) if k == 3 else [random.randint(0, big) for _ in range(k)]
        if k == 1 and r[0] == 0: continue
        if k == 3 and sum(1 for v in r if v == 1) >= 2: continue
        s = random.choice([random.randint(0, 5), random.randint(0, 60)])
        conc = indep.signature(indep.State(r, indep.BLUES[k], f, s))
        typ = indep.type_of(k, f, r, s, Cd, Cs)
        rr, ss = indep.sym_state(typ, Cd, Cs)
        try:
            sy = indep.signature(indep.State(rr, indep.BLUES[k], f, ss))
        except indep.Undecided:
            und += 1; continue
        if sy == conc: ok += 1
        else: bad += 1; print('DIFF', k, f, r, s)
    print('agree', ok, 'disagree', bad, 'undecided', und)
