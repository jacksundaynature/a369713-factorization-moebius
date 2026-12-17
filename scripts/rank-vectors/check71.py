"""Numbers of partitions into at most k blocks, k <= 5, for two pairs of types found by hunt3.py (exact)."""
from rankvec import table
from fractions import Fraction
from math import prod
def A(l,k):
    r,z=table(k,max(l)); t=sum(Fraction(prod(x[e] for e in l),w) for x,w in zip(r,z)); assert t.denominator==1; return int(t)
for a,b in (((26,23,9,7,6),(31,14,13,8,5)),((54,17,7,6),(55,14,10,5))):
    print(sum(a),sum(b)); 
    for k in range(1,6): print(k,A(a,k),A(b,k),A(a,k)==A(b,k))
