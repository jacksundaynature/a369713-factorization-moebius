"""Fresh REQ-363 checks using the independent referee routines of REQ-361.

No author mathematical implementation is imported. All output stays in cwd.
"""
import sys
sys.dont_write_bytecode = True
from refcheck import *
from verify_moves import *


def emit(*args):
    print(*args, flush=True)


def main():
    lm = check_local()
    la = Diagram(G, [sum(G)])
    lb = Diagram([18] + [31]*5, [62, 111])
    local_isos = isomorphisms(la, lb)
    assert len(local_isos) == 1 and local_isos[0] == lm
    emit('local:', la.summary(), lb.summary(), 'isomorphisms', len(local_isos),
         'ordered comparisons', len(lm)**2)
    ce = Diagram([1] + [10]*4, [41])
    assert unit(ce, (canon([1] + [10]*4),))
    emit('unit counterexample:', ce.summary(), 'U1/U2 PASS')

    a, b = Diagram(*EX), Diagram(*EXP)
    mm = isomorphisms(a, b)
    assert len(mm) == 1
    assert check_exception(a, b, mm[0])
    assert not check_N(a, b, mm[0])[0]
    assert check_B(a, b, mm[0]) is None
    assert mm[0][((31,)*3,)] == ((31,31),(31,31))
    C = canon((5,18,31))
    assert all(G in r for r in a.rs)
    assert sum(C in r for r in a.rs) == 1
    assert not expansion(G) and not expansion(C)
    emit('Example 32.6:', a.summary(), b.summary(), 'isomorphisms', len(mm),
         'R+ formula', len(a.d), 'N*/B exclusions PASS')

    c, d = Diagram(*CORE_A), Diagram(*CORE_B)
    ms = isomorphisms(c, d)
    assert len(ms) == 16
    certs = [check_N(c,d,m) for m in ms]
    assert all(ok for ok, _ in certs)
    # Check the stronger (N), not merely admissible*, multiplicity condition.
    for _, (x,y,_) in certs:
        for p,z in ((c,x),(d,y)):
            for g in z:
                u = next(v for v,n in Counter(g).items() if n>=2)
                assert Counter(p.w)[u] == Counter(g)[u]
    emit('213-element core:', c.summary(), d.summary(), 'isomorphisms', len(ms),
         'all sixteen (N) certificates PASS')

    A = Diagram([1000*x for x in CORE_A[0]] + EX[0],
                [1000*x for x in CORE_A[1]] + EX[1])
    B = Diagram([1000*x for x in CORE_B[0]] + EXP[0],
                [1000*x for x in CORE_B[1]] + EXP[1])
    emit('Example 32.7 diagrams regenerated:', A.summary(), B.summary())
    bigmaps = isomorphisms(A,B)
    assert len(bigmaps) == 16
    scale = lambda f: canon(tuple(1000*x for x in g) for g in f)
    unscale = lambda f: canon(tuple(x//1000 for x in g) for g in f)
    assert len(A.d) == 217*138 and len(A.fib) == 213*126
    assert len(B.d) == 217*138 and len(B.fib) == 213*126
    assert all(G in r for r in A.rs) and sum(C in r for r in A.rs) == 3
    for bm in bigmaps:
        matches = [cm for cm in ms if all(bm[scale(f)] == scale(cm[f]) for f in c.d)]
        assert len(matches) == 1
        cm = matches[0]
        ok, (x,y,ps) = check_N(c,d,cm)
        assert ok
        X = frozenset(tuple(1000*z for z in g) for g in x)
        Y = frozenset(tuple(1000*z for z in g) for g in y)
        assert admissible(A,X) and admissible(B,Y)
        psi = {tuple(1000*z for z in g):tuple(1000*z for z in h) for g,h in ps.items()}
        for g in a.groups:
            if not (inside(g,G) and Counter(g)[31]>=2):
                psi[g] = g
        assert bm[((31,)*3,)] == ((31,31),(31,31))
        assert bm[(G,)] == H
        for f in A.d:
            core = tuple(g for g in f if g[0]>=1000)
            low = tuple(g for g in f if g[0]<1000)
            assert canon(scale(cm[unscale(core)]) + mm[0][low]) == bm[f]
            ef = rewrite(f,X)
            fg = tuple(g for g in ef if inside(g,G) and Counter(g)[31]>=2)
            rest = tuple(g for g in ef if not (inside(g,G) and Counter(g)[31]>=2))
            assert canon(local_map(fg) + tuple(psi[g] for g in rest)) == rewrite(bm[f],Y)
    emit('Example 32.7:', 'complete isomorphisms', len(bigmaps),
         'product and R+ formula comparisons', len(bigmaps)*len(A.d), 'PASS')
    emit('ALL CURRENT CHECKS PASS')


if __name__ == '__main__':
    main()
