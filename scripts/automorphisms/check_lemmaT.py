"""Sanity check of Lemma T': distinct unit-free elements pi != pi' have
different sets L(pi) = {sigma <= pi : sigma has a unit block}."""
import sys
from vposet import build, partitions_of
def downset(v, dn):
    s={v}; st=[v]
    while st:
        x=st.pop()
        for y in dn[x]:
            if y not in s: s.add(y); st.append(y)
    return s
bad=0; tot=0
for n in range(2,int(sys.argv[1])+1):
    for lam in partitions_of(n):
        el,idx,up,dn,rk=build(lam)
        hasunit=[any(sum(b)==1 for b in e) for e in el]
        seen={}
        for v in range(len(el)):
            if hasunit[v]: continue
            L=frozenset(x for x in downset(v,dn) if hasunit[x])
            tot+=1
            if L in seen: bad+=1; print("COUNTEREXAMPLE",lam,el[v],el[seen[L]])
            seen[L]=v
print("unit-free elements checked:",tot,"collisions:",bad)
