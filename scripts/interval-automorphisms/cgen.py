"""For each of the nine kinds: every automorphism, whether good, and the elements it moves;
twin pairs (same lower covers, rank >= 2)."""
from autlib import *
for s in NINE:
    p = Poset(parse(s))
    twins = [(fmt(p.el[i]), fmt(p.el[j])) for i in range(len(p.el)) for j in range(i+1, len(p.el))
             if p.r[i] >= 2 and p.lo[i] == p.lo[j]]
    print(s, "twins", twins)
    for f in aut_list(p):
        mv = [fmt(p.el[i]) + "->" + fmt(p.el[f[i]]) for i in range(len(f)) if f[i] != i]
        print("   good" if good(p, f) else "   bad ", mv)
