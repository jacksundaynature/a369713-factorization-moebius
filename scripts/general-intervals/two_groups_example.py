# independent check (parent) of the two-group example: is G2 still separated after replacing G1?
import itertools, importlib.util, sys
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'c3_counterexample.py')).read().split("R=reals(W,y)")[0]   # reuse its functions
exec(src)
W=[10,11,40,40,40,42,119,119,119,119,160,160,198,317,317,317,504,505]; y=[476,518,596,596,951]
def sep(W,y,u,k):
    R=reals(W,y); M=groups(R); G=(u,)*k; b=k*u
    sf=all(sum(g) not in W for g in M)
    c1=bool(R) and all(G in r and all(c.count(u)<=1 for c in r if c!=G) for r in R)
    c2=all(sum(g)!=sum(h) for g in M if set(g)=={u} for h in M if set(h)!={u})
    W2=sorted(W+[u]); y2=list(y); y2.remove(b); y2+=[2*u,b-u]
    R2=reals(W2,y2); M2=groups(R2)
    def std(r):
        r=list(r)
        for c in ((u,u),(u,)*(k-1)):
            if c not in r: return False
            r.remove(c)
        return all(c.count(u)<=1 for c in r)
    c3=bool(R2) and all(std(r) for r in R2) and all(sum(g)!=sum(h) for g in M2 if set(g)=={u} for h in M2 if set(h)!={u})
    return dict(real=len(R),sf=sf,C1=c1,C2=c2,C3=c3,real2=len(R2),size=size(R)), (W2,y2)
a,(W1,y1)=sep(W,y,317,3); print("G1=317^3 in (W,y):",a)
b,(W2,y2)=sep(W,y,119,4); print("G2=119^4 in (W,y):",b)
c,(W12,y12)=sep(W1,y1,119,4); print("G2 in (W1,y1):",c)
d,_=sep(W2,y2,317,3); print("G1 in (W2,y2):",d)
print("size W12:", size(reals(W12,y12)), "realizations:", len(reals(W12,y12)))
print("value-injective (W,y):", all(len({g for g in groups(reals(W,y)) if sum(g)==s})==1 for s in {sum(g) for g in groups(reals(W,y))}))
