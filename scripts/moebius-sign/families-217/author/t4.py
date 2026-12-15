# Check the double-detachment identity (**) and test per-atom domination, on intervals [W,v]
# where W has a free pair x (last coordinate).
import sys, random, itertools
from vp import *
def free_pair_data(W, v):
    n=len(W[0]); x=n-1
    W=norm(W); v=norm(v)
    W0=list(W); 
    ex=tuple(1 if i==x else 0 for i in range(n))
    W0.remove(ex); W0.remove(ex)
    mt=mobius_to(W,v)
    r=len(W)-len(v)
    # classify E
    A={}; Cc={}
    types=sorted(set(W0))
    for b in types:
        z=list(W0); z.remove(b); z=norm(z+[vadd(b,ex),ex])
        if z in mt: A[z]=mt[z]
    for i in range(len(W0)):
        for j in range(i+1,len(W0)):
            z=list(W0); bi,bj=W0[i],W0[j]; z.remove(bi); z.remove(bj)
            z=norm(z+[vadd(bi,ex),vadd(bj,ex)])
            if z in mt: Cc[z]=mt[z]
    return mt[W], A, Cc, r, mt
