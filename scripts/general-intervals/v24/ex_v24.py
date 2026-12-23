"""Slices of the examples of v24.md, from the definitions (realizations by realiz, families by packing)."""
import itertools
from collections import Counter
exec(open('ex339.py').read().split("check((7,13")[0]);T=lambda s:tuple(sorted(s))
def fam(R):
    # values (multisets) of all families packing into R
    def parts(g):
        g=list(g)
        if not g: yield [];return
        a,rest=g[0],g[1:]
        for k in range(len(rest)+1):
            for ix in itertools.combinations(range(len(rest)),k):
                b=[a]+[rest[i] for i in ix]
                for p in parts([rest[i] for i in range(len(rest)) if i not in ix]): yield [b]+p
    S={()}
    for g in R:
        v={T(map(sum,p)) for p in parts(g)};S={T(s+x) for s in S for x in v}
    return S
def sub(a,b): return not (Counter(b)-Counter(a))
def has(R,g1,g2): return any(sub(R[i],g1) and sub(R[j],g2) for i in range(len(R)) for j in range(len(R)) if i!=j) or any(sub(r,g1+g2) for r in R)
def deltas(W,y):
    R=realiz(W,y);out=[]
    for c in sorted(set(W)):
        for x in sorted(set(W)):
            e=2*c-x
            if x<e and e in W and Counter(W)[c]>=3 and any(has(r,(c,c,c),(x,e)) or has(r,(c,c),(c,x,e)) for r in R): out.append((c,x,e))
    return out
for W,y,(c,x,e) in [((3,3,4,5,5,5,6,7,7),(9,10,11,15),(5,3,7)),((4,5,6,6,6,6,7,7,8),(11,12,14,18),(6,5,7)),((4,5,6,6,6,6,7,7,8),(11,12,14,18),(6,4,8)),((3,3,3,3,4,4,4,5),(8,9,12),(4,3,5))]:
    R=realiz(W,y);D=deltas(W,y);W0=T((Counter(W)-Counter((c,c,c,x,e))).elements());y0=T((Counter(y)-Counter((2*c,3*c))).elements())
    P0=set().union(*[fam(r) for r in realiz(W0,y0)])
    side=[r for r in R if not has(r,(c,c,c),(x,e)) and not has(r,(c,c),(c,x,e))]
    safe=[r for r in side if not any(has(r,(a,a,a),(b,d)) for a,b,d in D)]
    K={'k':(2*c,c,x,e),'m':(2*c,c,c,c),'cx':(c+x,c,c,e),'ce':(c+e,c,c,x),'h':(3*c,x,e),'v':(3*c,c,c),'km':(2*c,2*c,c),'kcx':(2*c,c+x,e),'kce':(2*c,c+e,x),'0':(c,c,c,x,e),'t':(2*c,3*c)}
    print('W',W,'y',y,'t',(c,x,e),'Delta cores',D,'W0',W0,'y0',y0,'|P0|',len(P0));print('  realizations',R);print('  side',side,'safe',safe)
    for nm,S in(('all',side),('safe',safe)):
        I=set().union(*[fam(r) for r in S]) if S else set();print('  slices',nm,{d:sorted(z for z in P0 if T(z+k) in I) for d,k in K.items()})
