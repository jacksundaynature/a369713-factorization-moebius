import sys
from vposet import build, partitions_of
def downset(v, down):
    seen={v}; st=[v]
    while st:
        x=st.pop()
        for y in down[x]:
            if y not in seen: seen.add(y); st.append(y)
    return seen
bad={'size':[], 'atoms':[], 'lc':[]}
for n in range(4, int(sys.argv[1])+1):
    for lam in partitions_of(n):
        el,idx,up,dn,rk=build(lam); N=sum(lam)
        coat=[i for i in range(len(el)) if rk[i]==N-2]
        def isunit(e): return any(sum(b)==1 for b in e)
        stats={}
        for c in coat:
            D=downset(c,dn)
            stats[c]=dict(size=len(D), atoms=sum(1 for z in D if rk[z]==1), lc=len(dn[c]))
        U=[c for c in coat if isunit(el[c])]; NU=[c for c in coat if not isunit(el[c])]
        if not NU: continue
        for k in bad:
            if min(stats[c][k] for c in U) <= max(stats[c][k] for c in NU): bad[k].append(lam)
for k,v in bad.items(): print(k, len(v), v[:30])
