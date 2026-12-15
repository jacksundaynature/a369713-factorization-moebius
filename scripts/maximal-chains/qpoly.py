import sys
from fractions import Fraction as F
from math import factorial
from simple_dp import make
from fit import interp, ev
from core import partitions
M=lambda j: F(factorial(j)*factorial(j-1),2**(j-1))
for k in range(2,int(sys.argv[1])+1):
    for lamp in partitions(k):
        if 1 in lamp: continue
        bottom,H=make(lamp)
        vals=[(j, H(bottom,j)/M(j)) for j in range(1,2*k+4)]
        c=interp(vals[:2*k+1]); assert all(ev(c,j)==v for j,v in vals)
        roots=[r for r in range(-k,1) if ev(c,r)==0]
        # Q(j) = P(j)(j-1)!/(j+k)!  degree k-1, interpolate
        qv=[(j, ev(c,j)*factorial(j-1)/F(factorial(j+k))) for j in range(1,k+3)]
        q=interp(qv[:k]); okq=all(ev(q,j)==v for j,v in qv)
        lc=1
        for l in lamp: lc*=factorial(l)
        print(lamp,"roots in [-k,0]:",roots,"Q poly(deg k-1)?",okq,"Q*2^k*prod(lam!) =",[str(x*2**k*lc) for x in q])
