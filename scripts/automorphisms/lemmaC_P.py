"""P(c): exist x,y < c in the lower interval of c, r(x)+r(y)=r(c), such that
no z < c lies above both x and y."""
import sys
from vposet import build, partitions_of
def downset(v, nbr):
    seen={v}; st=[v]
    while st:
        x=st.pop()
        for y in nbr[x]:
            if y not in seen: seen.add(y); st.append(y)
    return seen
def P(c, el, up, dn, rk):
    D=downset(c,dn); R=rk[c]
    # for each x in D, the set of coatoms of [.,c] (lower covers of c) above x
    lcs=dn[c]
    above={}
    lcdown={w:downset(w,dn) for w in lcs}
    for x in D:
        if x==c: continue
        above[x]=frozenset(w for w in lcs if x in lcdown[w])
    byr={}
    for x in above: byr.setdefault(rk[x],[]).append(x)
    for r in byr:
        s=R-r
        if s<r or s not in byr: continue
        for x in byr[r]:
            for y in byr[s]:
                if not (above[x] & above[y]): return (el[x],el[y])
    return None
if __name__=="__main__":
    for n in range(3,int(sys.argv[1])+1):
        for lam in partitions_of(n):
            el,idx,up,dn,rk=build(lam); N=sum(lam)
            res=[]
            for c in range(len(el)):
                if rk[c]!=N-2: continue
                unit=any(sum(b)==1 for b in el[c])
                p=P(c,el,up,dn,rk)
                res.append((unit,p is not None))
            okU=all(not p for u,p in res if u); okN=all(p for u,p in res if not u)
            print(lam, 'unit-coatoms fail P:',okU,' nonunit satisfy P:',okN, flush=True)
