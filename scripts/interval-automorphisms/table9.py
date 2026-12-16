"""(3) The nine small components: |Aut down K| two ways, |G_K| two ways, structure."""
from autlib import *
from common import partners, compose

def inv(f):
    g = [0]*len(f)
    for i, j in enumerate(f):
        g[j] = i
    return tuple(g)

def elem_orders(fs):
    n = len(fs[0]); e = tuple(range(n)); out = []
    for f in fs:
        k, g = 1, f
        while g != e:
            g = compose(f, g); k += 1
        out.append(k)
    return sorted(out)

for s in NINE:
    t = parse(s)
    p = Poset(t)
    A = aut_order(p)
    L = aut_list(p)
    Gp = [f for f in L if good(p, f)]
    m, gl = gluings(t)
    # normality of G in Aut and complement
    Gs = set(Gp)
    normal = all(compose(compose(a, g), inv(a)) in Gs for a in L for g in Gp)
    comps = [f for f in L if f not in Gs]
    # complement: subgroup H with |H| = |A|/|G|, H cap G = 1
    idx = len(L) // len(Gp)
    e = tuple(range(len(p.el)))
    compl = None
    for H in it.combinations([f for f in L if f != e], idx - 1):
        H = set(H) | {e}
        if all(compose(a, b) in H for a in H for b in H) and not (H & Gs) - {e}:
            compl = [fmt(p.el[i]) + "<->" + fmt(p.el[f[i]]) for f in H if f != e for i in range(len(f)) if f[i] > i]
            break
    # normal-form partners
    nfp = []
    for t2, q in partners(p):
        if nf(t2) == canon(t2) and len(components(t2)) == 1:
            nfp.append(fmt(t2))
    print(s, "|down|", len(p.el), "AutA", A, "AutB", len(L), "G_good", len(Gp), "G_glue", len(gl),
          "orders", elem_orders(L), "Gnormal", normal, "complement", compl, "NFpartners", nfp)
