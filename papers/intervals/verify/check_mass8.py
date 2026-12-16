"""check_mass8: every multiset xbar of non-unit monomials of total degree <= 8, up to
renaming colours (connected or not, including the empty one).
  (1) the isomorphism classes of the lower intervals [0, x] (exact);
  (2) the normal form N: idempotent, and [0, N(x)] isomorphic to [0, x] (also when
      N(x) has degree > 8);
  (3) Theorem 1.1 for these x: inside every class, a bijection psi satisfying
      Theorem I (a), (b) exists from N(x) to N(representative) (the converse holds
      by Theorem I, so classes are exactly the psi-classes of the normal forms);
  (4) the base of Theorem 4.1 (Theorem C): the single-block intervals V_B, |B| <= 5,
      isomorphic to a lower interval with >= 2 non-unit blocks, and all those
      partners (every multi-block xbar of rank <= 4 has degree <= 8);
  (5) Theorem 2.2 and Corollary 2.3: |[0,x]| is the product over components, and
      equals the product of the |V_B| iff any two blocks share at most one unit;
  (6) counts of types and classes by degree (Table 7.2).
"""
import collections as co
from common import (Poset, canon, components, emit, fmt, iso_exists, mass, nf,
                    findpsi, MonoPoset, rank, tops_mass)

classes = []          # list of dicts
bins = co.defaultdict(list)
records = []
problems = []
nf_changed = 0
psi_checks = 0
single_size = {}
product_checks = 0
by_mass_types = co.Counter()
by_mass_new_classes = co.Counter()
connected_types = 0

for t in tops_mass(8):
    p = Poset(t)
    nt = nf(t)
    if nf(nt) != nt:
        problems.append(["N not idempotent", fmt(t)])
    if nt != t:
        nf_changed += 1
        if not iso_exists(p, Poset(nt)):
            problems.append(["N changes the interval", fmt(t)])
    # (5) components and products
    comps = components(t)
    connected_types += len(comps) == 1
    prod_c = 1
    for c in comps:
        prod_c *= len(Poset(c))
    if prod_c != len(p):
        problems.append(["Theorem 2.2 size", fmt(t)])
    prod_b = 1
    for b in t:
        if b not in single_size:
            single_size[b] = len(Poset((b,)))
        prod_b *= single_size[b]
    share_le1 = all(sum(min(x, y) for x, y in zip(t[i], t[j])) <= 1
                    for i in range(len(t)) for j in range(i + 1, len(t)))
    if share_le1 != (prod_b == len(p)):
        problems.append(["Corollary 2.3", fmt(t)])
    product_checks += 1
    # (1) classify
    found = None
    for ci in bins[p.key]:
        if iso_exists(p, classes[ci]["pos"]):
            found = ci
            break
    by_mass_types[mass(t)] += 1
    if found is None:
        found = len(classes)
        bins[p.key].append(found)
        classes.append({"pos": p, "mono": MonoPoset(nt), "tops": []})
        by_mass_new_classes[mass(t)] += 1
    else:
        psi_checks += 1
        if findpsi(MonoPoset(nt), classes[found]["mono"]) is None:
            problems.append(["no psi between normal forms", fmt(t), fmt(classes[found]["pos"].top)])
    classes[found]["tops"].append(t)
    records.append(t)

# (4) base of Theorem C
base = {}
multi_rank_le4 = sum(1 for t in records if len(t) >= 2 and rank(t) <= 4)
for c in classes:
    singles = [t for t in c["tops"] if len(t) == 1 and mass(t) <= 5]
    multis = [t for t in c["tops"] if len(t) >= 2]
    for s in singles:
        if multis:
            base[fmt(s)] = sorted(fmt(t) for t in multis)
expected_base = {
    "{uv2}": 5, "{u3}": 2, "{u4}": 1, "{uv3}": 2, "{uv4}": 1}
base_ok = {k: len(v) for k, v in base.items()} == expected_base

nontrivial = sum(1 for c in classes if len(c["tops"]) > 1)
pairs = sum(len(c["tops"]) * (len(c["tops"]) - 1) // 2 for c in classes)
cum_types = 0
cum_classes = 0
table = {}
for m in sorted(by_mass_types):
    cum_types += by_mass_types[m]
    cum_classes += by_mass_new_classes[m]
    table[m] = [by_mass_types[m], cum_types, cum_classes]

ok = (not problems and len(records) == 1011 and len(classes) == 365 and base_ok
      and multi_rank_le4 == 260)
emit("mass8", ok, {
    "types": len(records), "connected_nonempty_types": connected_types,
    "classes": len(classes), "classes_with_more_than_one_type": nontrivial,
    "same_class_pairs": pairs, "psi_checks_to_representative": psi_checks,
    "normal_form_changed": nf_changed, "product_checks": product_checks,
    "theorem_C_base_multiblock_rank_le4": multi_rank_le4,
    "theorem_C_base_partners": base,
    "table_degree:[types,cumulative_types,cumulative_classes]": table,
    "problems": problems[:20]})
