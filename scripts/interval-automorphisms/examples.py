"""Examples for the report: |G_K| (self-gluings), global colour permutations preserving K,
|Aut down K| (method A and full enumeration)."""
import itertools as it
from autlib import *

def colour_perms(t):
    k = len(t[0])
    return sum(1 for s in it.permutations(range(k))
               if tuple(sorted(tuple(b[s[j]] for j in range(k)) for b in t)) == tuple(sorted(t)))

for s in ["uvw,uva", "u2v,u2,uv", "u2v,u2v", "uv,uv", "u2v,uvw", "uvw,uva,uvb", "u2v2,u2w2", "uvw,uwa,uva"]:
    t = parse(s)
    p = Poset(t)
    m, gl = gluings(t)
    print(s, "comps", len(components(t)), "normal", nf(t) == canon(t), "|down|", len(p.el),
          "AutA", aut_order(p), "AutEnum", len(all_auts(p)), "G", len(gl), "colourperms", colour_perms(t))
