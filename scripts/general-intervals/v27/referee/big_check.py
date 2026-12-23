"""Check every Example 9.7 isomorphism against an explicit R+ certificate."""
from refcheck import *
from verify_moves import *
a,b,mm,c,d,ms=pickle.load(open('small.pkl','rb'))
A,B,bigmaps=pickle.load(open('big.pkl','rb'))
scale=lambda f:canon(tuple(1000*x for x in g) for g in f)
unscale=lambda f:canon(tuple(x//1000 for x in g) for g in f)
ex=mm[0];uv=canon((31,18));count=0
for bm in bigmaps:
    matches=[cm for cm in ms if all(bm[scale(f)]==scale(cm[f]) for f in c.d)]
    assert len(matches)==1
    cm=matches[0];ok,cert=check_N(c,d,cm);assert ok
    x,y,ps=cert
    X=frozenset(tuple(1000*z for z in g) for g in x);Y=frozenset(tuple(1000*z for z in g) for g in y)
    psi={tuple(1000*z for z in g):tuple(1000*z for z in h) for g,h in ps.items()}
    for g in a.groups:
        if not(inside(g,G) and Counter(g)[31]>=2):psi[g]=g
    for f in A.d:
        core=tuple(g for g in f if g[0]>=1000);low=tuple(g for g in f if g[0]<1000)
        assert canon(scale(cm[unscale(core)])+ex[low])==bm[f]
        ef=rewrite(f,X);fg=tuple(g for g in ef if inside(g,G) and Counter(g)[31]>=2)
        rest=tuple(g for g in ef if not(inside(g,G) and Counter(g)[31]>=2))
        assert canon(local_map(fg)+tuple(psi[g] for g in rest))==rewrite(bm[f],Y)
    g=(17000,17000,53000)
    assert len(bm[(g,)])==2 and len(bm[(G,)])==2
    count+=1
print('complete diagram isomorphisms checked',count)
print('R+ formula checks',count*len(A.d))
print('product decomposition and full formula PASS')
# A common G may itself be a unit under Definition 9.1 alone.
p=Diagram([1]+[10]*4,[41]);U0=(canon([1]+[10]*4),)
assert unit(p,U0)
print('remark counterexample',p.summary(),'unit',U0)
