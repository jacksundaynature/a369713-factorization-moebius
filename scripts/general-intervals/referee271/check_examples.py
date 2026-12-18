"""Theorem 4 (K_k), Theorem 5 example, Section 2 example."""
import sys
from core import realizations, groups_M, is_sumfree, is_reduced, interval, automorphisms, rank_sizes, is_simple
from gluing import data, local_gluings


def report(name, W, y, zero, gluings=False):
    reals = realizations(W, y, zero)
    M = groups_M(reals)
    elems, up = interval(W, y, zero)
    auts = automorphisms(elems, up)
    simp = [e for e in elems if is_simple(e, W)]
    sp = sum(1 for a in auts if all(is_simple(a[e], W) == is_simple(e, W) for e in elems))
    line = (f"{name}: sumfree={is_sumfree(W, M, zero)} reduced={is_reduced(W, y, reals, zero)} "
            f"realizations={len([R for R in reals])} |M|={len(M)} size={len(elems)} ranks={rank_sizes(elems)} "
            f"aut={len(auts)} simple_preserving={sp}")
    if gluings:
        d = data(W, y, zero)
        lg = local_gluings(d, d, zero, zero)
        line += f" local_gluings={len(lg)}"
    print(line, flush=True)
    return reals, M, elems, up, auts


def K(k, a, b, c):
    return [a, b] + [c] * (2 * k + 3), [c2(c)] * (k + 1) + [c3(c)]


def c2(c):
    return tuple(2 * x for x in c) if isinstance(c, tuple) else 2 * c


def c3(c):
    return tuple(3 * x for x in c) if isinstance(c, tuple) else 3 * c


if __name__ == "__main__":
    for (a, b, c, zero) in [(3, 5, 4, 0), ((2, 0), (0, 2), (1, 1), (0, 0)), (1, 7, 4, 0)]:
        for k in range(4):
            W, y = K(k, a, b, c)
            reals, M, elems, up, auts = report(f"K_{k} a={a} b={b} c={c} (6k+11={6*k+11})", W, y, zero,
                                               gluings=(k <= 2))
            # atoms ab,ac,bc permuted?
            atoms = [e for e in elems if len(e) == len(W) - 1]
            print("   reals:", [[cl for cl in R if len(cl) > 1] for R in reals])
    # Theorem 5 example
    report("Thm5 ex W={11..16} y={25,27,29}", list(range(11, 17)), [25, 27, 29], 0, gluings=True)
    # Section 2 example
    report("Sec2 ex W={1,1,3,3,5} y={6,7}", [1, 1, 3, 3, 5], [6, 7], 0, gluings=True)
