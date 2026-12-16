"""check_local: the local finite inputs of Section 6, each over ALL partners.
For a source multiset t, a partner is any multiset t' (up to renaming colours, not
necessarily connected or in normal form) with [0, t'] isomorphic to [0, t]; all
partners and all isomorphisms are enumerated (common.partners, common.isos).
  (0) the atom-graph enumeration used for partners: graphs with 1..4 edges agree
      with a brute-force enumeration; the counts for 1..5 edges are 2,5,14,38,107;
  (1) Lemma 6.4 (Lemma S2) and Proposition 6.8: sources {u3v,u2}, {u4v,u2};
  (2) Proposition 6.9 (a)-(d): 23 sources in which {u2v} is never sent to a
      non-simple element;
  (3) Lemma 6.13, the nine small components of Theorem 1.2: every isomorphism whose
      bad elements form crossed twin pairs becomes good after precomposition with an
      automorphism of the source;
  (4) Lemma 6.11 (Lemma S), finite part: the automorphisms of V(2,1), V(3,1), V(4),
      V(5); the good ones are exactly the monomial-induced ones.
"""
from common import (Poset, compose, emit, fmt, good, graphs, graphs_bruteforce, isos,
                    parse, partners, twin_eligible)

result = {}
problems = []

# (0) atom graphs
gcounts = [len(graphs(a)) for a in range(1, 6)]
brute = [len(graphs_bruteforce(a)) for a in range(1, 5)]
same = all(set(graphs(a)) == graphs_bruteforce(a) for a in range(1, 5))
result["atom_graph_counts_1_to_5"] = gcounts
result["atom_graph_bruteforce_1_to_4"] = brute
if gcounts != [2, 5, 14, 38, 107] or not same:
    problems.append("atom graph enumeration")


def mono_index(p, s, monomial):
    """Index in p of the simple element {monomial} (monomial given in the colours of s)."""
    return p.idx[(monomial,)]


def survey(s, distinguished=None):
    t = parse(s)
    p = Poset(t)
    rows = []
    for t2, q in partners(p):
        fs = list(isos(p, q))
        row = {"partner": fmt(t2), "elements": len(q), "isomorphisms": len(fs)}
        if distinguished is not None:
            i = p.idx[(distinguished,)]
            row["distinguished_made_nonsimple"] = sum(len(q.el[f[i]]) != 1 for f in fs)
        row["simple_made_nonsimple"] = sorted({fmt(p.el[i]) for f in fs for i in range(len(f))
                                               if len(p.el[i]) == 1 and len(q.el[f[i]]) != 1})
        rows.append((t2, q, fs, row))
    return t, p, rows


# (1) Lemma S2 / Proposition 6.8
t1, p1, rows1 = survey("u3v,u2")
t2, p2, rows2 = survey("u4v,u2")
u3v = (3, 1)
u2v = (2, 1)
res1 = []
for t, q, fs, row in rows1:
    row["u3v_made_nonsimple"] = sum(len(q.el[f[p1.idx[(u3v,)]]]) != 1 for f in fs)
    row["u2v_made_nonsimple"] = sum(len(q.el[f[p1.idx[(u2v,)]]]) != 1 for f in fs)
    res1.append(row)
res2 = [row for _, _, _, row in rows2]
result["S2_t1={u3v,u2}"] = {"elements": len(p1), "partners": res1}
result["S2_t2={u4v,u2}"] = {"elements": len(p2), "partners": res2}
ok1 = (len(rows1) == 2 and len(rows2) == 1 and res2[0]["simple_made_nonsimple"] == []
       and all(r["u2v_made_nonsimple"] == 0 for r in res1)
       and all((r["u3v_made_nonsimple"] > 0) == (r["partner"].count(",") == 0) for r in res1))
if not ok1:
    problems.append("Lemma S2")

# (2) Proposition 6.9
srcs = ["u2v,u3", "u2v,uvw", "u2v,u2w2", "u2v,uv3", "u2v,u2wa"]
aa = ["u2", "uv", "uv2", "u2w", "u2v"]
srcs += ["u2v," + a + "," + b for i, a in enumerate(aa) for b in aa[i:]]
srcs += ["u2v,u2w,u2a", "u2v,uv2,v2", "u2v,u2w,uw"]
p44 = {}
n_cases = n_isos = 0
for s in srcs:
    t, p, rows = survey(s)
    k = len(t[0])
    d = (2, 1) + (0,) * (k - 2)
    i = p.idx[(d,)]
    cnt = sum(len(q.el[f[i]]) != 1 for _, q, fs, _ in rows for f in fs)
    p44[s] = {"partners": len(rows), "isomorphisms": sum(len(fs) for _, _, fs, _ in rows),
              "u2v_made_nonsimple": cnt}
    n_cases += len(rows)
    n_isos += sum(len(fs) for _, _, fs, _ in rows)
    if cnt:
        problems.append(["Proposition 6.9", s])
result["P6.9_sources"] = len(srcs)
result["P6.9_source_partner_cases"] = n_cases
result["P6.9_isomorphisms"] = n_isos
result["P6.9"] = p44

# (3) the nine small components
tiny = {}
tot = elig = fixd = 0
for s in ["u5", "u3,u2", "u3,u3", "u4,u2", "u2v,u2", "u2v,uv", "u2v,uv2", "u2v,u2w", "u2v,u2v"]:
    t, p, rows = survey(s)
    auts = list(isos(p, p))
    info = {"automorphisms": len(auts), "partners": []}
    for t2, q, fs, row in rows:
        e = [f for f in fs if twin_eligible(p, q, f)]
        fx = [f for f in e if any(good(p, q, compose(f, b)) for b in auts)]
        fx_all = [f for f in fs if any(good(p, q, compose(f, b)) for b in auts)]
        info["partners"].append({"partner": fmt(t2), "isomorphisms": len(fs),
                                 "eligible": len(e), "eligible_fixable": len(fx),
                                 "fixable_among_all": len(fx_all)})
        tot += len(fs)
        elig += len(e)
        fixd += len(fx)
        if len(fx) != len(e):
            problems.append(["small component not fixable", s, fmt(t2)])
    tiny[s] = info
result["small_components"] = tiny
result["small_components_totals[isos,eligible,eligible_fixable]"] = [tot, elig, fixd]

# (4) Lemma S finite part
lemS = {}
for s, exp in [("u2v", (2, 2, 2)), ("u3v", (2, 1, 1)), ("u4", (2, 1, 1)), ("u5", (4, 1, 1))]:
    p = Poset(parse(s))
    fs = list(isos(p, p))
    gs = [f for f in fs if good(p, p, f)]
    induced = 0
    for f in gs:
        psi = {z[0]: p.el[f[i]][0] for i, z in enumerate(p.el) if len(z) == 1}
        if all(tuple(sorted(psi[b] for b in z)) == p.el[f[i]] for i, z in enumerate(p.el)):
            induced += 1
    lemS[s] = [len(fs), len(gs), induced]
    if tuple(lemS[s]) != exp:
        problems.append(["Lemma S", s])
result["LemmaS[aut,good,good_induced]"] = lemS

ok = not problems and [tot, elig, fixd] == [44, 38, 38] and n_cases == 44 and len(srcs) == 23
result["problems"] = problems
emit("local", ok, result)
