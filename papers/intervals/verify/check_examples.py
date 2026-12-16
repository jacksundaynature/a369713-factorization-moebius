"""check_examples: the examples and counterexamples of Sections 2, 6 and 7.
  (1) Proposition 2.6: in V_(2,2,1) the interval [a|b|c|ab, ab|abc] has 6 elements,
      rank 2 and 4 middle elements; every lower interval of rank 2 has <= 3 middle
      elements (all multisets of rank 2, up to renaming colours); the upper interval
      above a|b|c|ab has 14 elements (Pi_4 has 15);
      in V_(5) the interval [1|1|1|2, 5] has 6 elements and is isomorphic to no lower
      interval of rank 3;
  (2) Proposition 7.1: x = {c2, b2c2, ac, abc}, y = {c2, b2c2, ab, abc}: both intervals
      have 136 elements and are isomorphic; the swap ab <-> ac satisfies (a) and (b) of
      Theorem I; x and y are in normal form and are not renamings of each other;
  (3) Example 6.1: the automorphisms of down{u4, u2} (two; the non-trivial one
      exchanges {u4} and {u3, u2});
  (4) Corollary 4.3: for every monomial B of degree 2..6 (colours a and up to six
      others), [0, {a2, B}] is isomorphic to V(B + a) iff
      B in {a2, a3, av, a2v, a3v, v2};
  (5) Example 7.2: {b2}^k + {ab2} and {ab}^k + {ab2} (k = 1..4), and
      {bc2, ac2} and {ab2, a2b}, have isomorphic lower intervals.
"""
import itertools as it
from common import (MonoPoset, Poset, _sums_ok, canon, emit, fmt, intparts, iso_exists,
                    isos, nf, parse, rank, tops_mass)

res = {}
problems = []

# (1) general intervals
names = ["a", "b", "c"]
full = Poset(((2, 2, 1),))
lo = ((1, 1, 0),)
hi = tuple(sorted(((1, 1, 0), (1, 1, 1))))


def interval(p, lo, hi):
    down = p.down()
    ilo, ihi = p.idx[lo], p.idx[hi]
    return [i for i in range(len(p.el)) if ilo in down[i] and i in down[ihi]]


iv = interval(full, lo, hi)
mids = [full.el[i] for i in iv if full.el[i] not in (lo, hi)]
res["V221_interval_size"] = len(iv)
res["V221_interval_rank"] = full.r[full.idx[hi]] - full.r[full.idx[lo]]
res["V221_middle"] = [fmt(z) for z in mids]
rank2 = [t for t in tops_mass(4) if rank(t) == 2]
max_mid = max(len(Poset(t)) - 2 for t in rank2)
res["rank2_lower_intervals"] = len(rank2)
res["rank2_lower_intervals_max_middle"] = max_mid
up = [i for i in range(len(full.el)) if full.idx[lo] in full.down()[i]]
res["V221_upper_interval_above_ab_size"] = len(up)
if len(iv) != 6 or len(mids) != 4 or max_mid != 3 or len(up) != 14:
    problems.append("Proposition 2.6 (2,2,1)")

v5 = Poset(((5,),))
iv5 = interval(v5, ((2,),), ((5,),))
# build the interval as a poset object for the isomorphism test
sub = {i: k for k, i in enumerate(iv5)}


class Sub:
    pass


S = Sub()
S.el = [v5.el[i] for i in iv5]
S.lo = [frozenset(sub[j] for j in v5.lo[i] if j in sub) for i in iv5]
S.up = [frozenset(sub[j] for j in v5.up[i] if j in sub) for i in iv5]
S.r = [v5.r[i] - v5.r[iv5[0]] for i in iv5]
from common import wl
import collections as co
S.colors = wl(S.lo, S.up, [(r, len(l), len(u)) for r, l, u in zip(S.r, S.lo, S.up)])
S.key = (len(S.el), tuple(sorted(co.Counter(S.colors).items())))
rank3 = [t for t in tops_mass(6) if rank(t) == 3]
hits = [fmt(t) for t in rank3 if next(isos(Poset(t), S, first=True), None) is not None]
res["V5_interval_size"] = len(iv5)
res["rank3_lower_intervals_compared"] = len(rank3)
res["rank3_lower_intervals_isomorphic"] = hits
if len(iv5) != 6 or hits:
    problems.append("Proposition 2.6 (5)")

# (2) the counterexample to the four rules
x = parse("c2,b2c2,ac,abc", ["a", "b", "c"])
y = parse("c2,b2c2,ab,abc", ["a", "b", "c"])
px, py = Poset(x), Poset(y)
mx, my = MonoPoset(x), MonoPoset(y)
swap = {(1, 1, 0): (1, 0, 1), (1, 0, 1): (1, 1, 0)}
f = tuple(my.idx[swap.get(b, b)] for b in mx.el)
g = [0] * len(f)
for i, j in enumerate(f):
    g[j] = i
psi_ok = (sorted(f) == list(range(len(f))) and _sums_ok(mx, my, f) and _sums_ok(my, mx, tuple(g))
          and all(mx.labels[i][1] == my.labels[f[i]][1] for i in range(len(f))))
res["counterexample_sizes"] = [len(px), len(py)]
res["counterexample_isomorphic"] = iso_exists(px, py)
res["counterexample_swap_satisfies_theorem_I"] = psi_ok
res["counterexample_normal_forms"] = [nf(canon(x)) == canon(x), nf(canon(y)) == canon(y)]
res["counterexample_not_renaming"] = canon(x) != canon(y)
if not (len(px) == 136 == len(py) and res["counterexample_isomorphic"] and psi_ok
        and all(res["counterexample_normal_forms"]) and res["counterexample_not_renaming"]):
    problems.append("Proposition 7.1")

# (3) down{u4, u2}
p = Poset(parse("u4,u2"))
auts = list(isos(p, p))
moved = [sorted(fmt(p.el[i]) for i in range(len(f)) if f[i] != i) for f in auts]
res["down{u4,u2}_size"] = len(p)
res["down{u4,u2}_automorphisms_moved"] = moved
if len(auts) != 2 or sorted(map(tuple, moved)) != [(), ("{u2,u3}", "{u4}")]:
    problems.append("Example 6.1")

# (4) Corollary 4.3 (family 1)
yes = []
tested = 0
for d in range(2, 7):
    for ea in range(d + 1):
        for mu in intparts(d - ea):
            B = (ea,) + tuple(sorted(mu, reverse=True))
            Ba = (ea + 1,) + B[1:]
            a2 = (2,) + (0,) * (len(B) - 1)
            tested += 1
            if iso_exists(Poset(tuple(sorted((a2, B)))), Poset((Ba,))):
                yes.append(("a" + (str(ea) if ea > 1 else "") if ea else "") + "".join(
                    "vwxyzs"[i] + (str(e) if e > 1 else "") for i, e in enumerate(B[1:])))
expected = {"a2", "a3", "av", "a2v", "a3v", "v2"}
res["family1_tested"] = tested
res["family1_isomorphic"] = sorted(yes)
if set(yes) != expected:
    problems.append("Corollary 4.3")

# (5) family 3 and family W
fam3 = []
for k in range(1, 5):
    s1 = ",".join(["b2"] * k + ["ab2"])
    s2 = ",".join(["ab"] * k + ["ab2"])
    fam3.append(iso_exists(Poset(parse(s1, ["a", "b"])), Poset(parse(s2, ["a", "b"]))))
famW = iso_exists(Poset(parse("bc2,ac2", ["a", "b", "c"])), Poset(parse("ab2,a2b", ["a", "b"])))
res["family3_k1_to_4"] = fam3
res["familyW_{bc2,ac2}_{ab2,a2b}"] = famW
if not all(fam3) or not famW:
    problems.append("Example 7.2")
res["problems"] = problems
emit("examples", not problems, res)
