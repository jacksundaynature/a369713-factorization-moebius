from fractions import Fraction as F
from math import comb, factorial as fa
from collections import Counter
from scripts import scripts, T
def lead_coeff(vals, deg):
    # vals: list of (x,y) with len deg+1 ; return coefficient of x^deg via divided differences
    xs=[F(x) for x,_ in vals]; ys=[F(y) for _,y in vals]
    for lev in range(1,len(xs)):
        ys=[(ys[i+1]-ys[i])/(xs[i+lev]-xs[i]) for i in range(len(ys)-1)]
    return ys[0]
for lp in [(4,),(2,2),(5,),(3,2),(6,),(4,2),(3,3),(2,2,2),(7,),(5,2),(4,3),(3,2,2)]:
    k=sum(lp); cw=Counter()
    for w,o in scripts(lp):
        if o>1: cw[w]+=o-1
    d=2*k-2
    vals=[(j, sum(c*T(w,j) for w,c in cw.items())) for j in range(1,d+2)]
    c2=lead_coeff(vals,d)*2**k
    pr=1
    for a in lp: pr*=fa(a)
    A=sum(3*comb(a,4) for a in lp); B=sum(comb(lp[i],2)*comb(lp[t],2) for i in range(len(lp)) for t in range(i+1,len(lp)))
    print(lp, 'c2', c2, 'P4 formula', (F(8,15)*A+F(4,15)*B)/pr, c2==(F(8,15)*A+F(4,15)*B)/pr, flush=True)
