"""Upper intervals above partitions with at most five blocks and at most two different ones
(paper 5, Theorem 2.14). For every type of relations one representative is taken; blocks are
written as vectors of exponents. Two representatives with the same number of blocks are compared:
isomorphic upper intervals occur only between equal types, except for {u,u} and {u,v}.
Standard library only; a few seconds.
"""
from math import gcd
from up_exc import up, isos, good

def reps(k):
    out = [("a^%d" % k, [(1, 0)] * k)]
    for m in range(1, k):
        n = k - m
        if m > n:
            continue
        out.append(("a^%d b^%d, no relation" % (m, n), [(1, 0)] * m + [(0, 1)] * n))
        for i in range(1, m + 1):
            for j in range(1, n + 1):
                if (i, j) in ((1, 1), (m, n)) or gcd(i, j) > 1:
                    continue
                out.append(("a^%d b^%d, %da=%db" % (m, n, i, j), [(j, 0)] * m + [(i, 0)] * n))
    return out

if __name__ == "__main__":
    for k in range(1, 6):
        r = reps(k)
        u = [up(w) for _, w in r]
        print("k =", k, "types", len(r))
        for i, (name, w) in enumerate(r):
            print("  ", name, "| elements", sum(map(len, u[i][0])), "| automorphisms", len(isos(u[i], u[i])),
                  "| bijections", len(good(w, w)))
            for j in range(i + 1, len(r)):
                g = bool(good(w, r[j][1]))
                h = bool(isos(u[i], u[j]))
                if g or h:
                    print("   ***", name, "~", r[j][0], "isomorphic", h, "bijection", g)
