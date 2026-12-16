"""check_R2: the finite parts of Section 5 and of the list of local isomorphisms.
  (1) Rule R2, basic isomorphisms: for T in {u3, u4, u3v, u4v}, all isomorphisms
      V_T -> down{u2, T/u}, and those equivariant for the shared atom s = uv
      (Phi(w+s) = Phi(w)+s whenever w, w+s lie in the domain, and the same for the
      inverse); expected counts 1/1, 2/2, 2/1, 1/1;
  (2) the product rule: V(u2v) is isomorphic to down{u2, uv} (and is 2 x 2);
  (3) Proposition 3.7 (local isomorphisms): the numbers of monomial-induced
      automorphisms of V_B for B of shape (2,1), (3,1), (4), (5), (2,2), (1,1,1),
      (3,2), (2,1,1): 2, 1, 1, 1, 2, 6, 1, 2.
"""
from common import Poset, emit, isos, parse

res = {}
problems = []
for s, t, exp in [("u3", "u2,u2", (1, 1)), ("u4", "u2,u3", (2, 2)),
                  ("u3v", "u2,u2v", (2, 1)), ("u4v", "u2,u3v", (1, 1))]:
    names = ["u", "v"]
    p = Poset(parse(s, names))
    q = Poset(parse(t, names))
    fs = list(isos(p, q))
    sh = (1, 1)
    eq = 0
    for f in fs:
        g = [0] * len(f)
        for i, j in enumerate(f):
            g[j] = i
        okf = True
        for left, right, h in [(p, q, f), (q, p, g)]:
            for i, z in enumerate(left.el):
                za = tuple(sorted(z + (sh,)))
                if za in left.idx and tuple(sorted(right.el[h[i]] + (sh,))) != right.el[h[left.idx[za]]]:
                    okf = False
        eq += okf
    res["R2_" + s] = [len(fs), eq]
    if (len(fs), eq) != exp:
        problems.append(["R2", s])

pa = Poset(parse("u2v"))
pb = Poset(parse("u2,uv"))
res["product_rule_V(u2v)_iso_down{u2,uv}"] = next(isos(pa, pb, first=True), None) is not None
res["V(u2v)_size"] = len(pa)
if not res["product_rule_V(u2v)_iso_down{u2,uv}"] or len(pa) != 4:
    problems.append("product rule")

local = {}
for s, exp in [("u2v", 2), ("u3v", 1), ("u4", 1), ("u5", 1), ("u2v2", 2), ("uvw", 6),
               ("u3v2", 1), ("u2vw", 2)]:
    p = Poset(parse(s))
    n = 0
    for f in isos(p, p):
        if any(len(z) == 1 and len(p.el[f[i]]) != 1 for i, z in enumerate(p.el)):
            continue
        psi = {z[0]: p.el[f[i]][0] for i, z in enumerate(p.el) if len(z) == 1}
        if all(tuple(sorted(psi[b] for b in z)) == p.el[f[i]] for i, z in enumerate(p.el)):
            n += 1
    local[s] = n
    if n != exp:
        problems.append(["local", s])
res["monomial_induced_automorphisms"] = local
res["problems"] = problems
emit("R2", not problems, res)
