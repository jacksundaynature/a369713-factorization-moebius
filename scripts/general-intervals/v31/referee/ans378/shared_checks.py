"""Targeted checks of equal-sum splitting and the shared-uv R2 extension."""
from verify import *


def main():
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
    signal.alarm(58)
    G = (11, 17, 23, 29)
    for k in (3, 4):
        T = (11,)*k + (17,)
        w = canon(G + T)
        a = Diagram(w, [sum(G), sum(T)])
        b = Diagram(w + (11,), [sum(G), 22, sum(T)-11])
        maps = isos(a, b)
        reverse = [{v: f for f, v in alpha.items()} for alpha in maps]
        checks = lemma_checks(a, maps)
        back = lemma_checks(b, reverse)
        h = canon((G, (11, 17)))
        f = canon(((11, 29), (17, 23), (11, 17)))
        assert h in a.d and f in a.d
        assert maps and all(len(alpha[f]) == len(alpha[h]) + 1 for alpha in maps)
        print(json.dumps({'shared_uv': {'k': k, 'families': [len(a.d), len(b.d)],
                                       'realizations': [len(a.r), len(b.r)],
                                       'isos': len(maps), 'forward_counts': checks,
                                       'reverse_counts': back,
                                       'explicit_shared_context_checked': True}}), flush=True)
    # Pure-four exception: the two rank-two elements can be exchanged.
    a = Diagram([7]*4, [28])
    autos = isos(a, a)
    print(json.dumps({'pure_four_control': {'automorphisms': len(autos),
                                           'counts': lemma_checks(a, autos)}}), flush=True)
    assert any(len(alpha[((7, 7), (7, 7))]) - len(alpha[((7,)*4,)]) == 0
               for alpha in autos)
    # The scaled example with a same-sum extra class, and its perturbed version.
    w = [1600]*4 + [2700]*6 + [3800, 3701, 3799]
    y = [5400, 5400, 7500, 7500, 8100]
    g = (1600, 1600, 1600, 2700)
    x = {(1600,)*3, g}
    for shift in (0, 6):
        ww = w[:]
        if shift:
            ww[ww.index(3799)] += shift
        yy = y[:]
        if shift:
            yy[yy.index(7500)] += shift
        yp = yy[:]
        yp.remove(7500)
        yp += [3200, 5900]
        a = Diagram(ww, yy)
        b = Diagram(ww + [1600], yp)
        maps = isos(a, b)
        assert len(maps) == 1 and maps[0] == {f: expand(f, x) for f in a.d}
        assert all(g in r for r in a.r)
        collision = [(t, m) for t in ((1600,)*2, (1600,)*3, (1600,1600,2700), g)
                     for m in a.m if m not in ((1600,)*2, (1600,)*3, (1600,1600,2700), g)
                     and sum(t) == sum(m)]
        print(json.dumps({'S3': {'shift': shift, 'families': [len(a.d), len(b.d)],
                                 'realizations': [len(a.r), len(b.r)],
                                 'isos': len(maps), 'C2_collisions': collision}}), flush=True)


if __name__ == '__main__':
    main()
