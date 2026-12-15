"""Check Y_k := 2^k (k-4)! * sum_{i1<i2<=k-2} binom(k-i2,2) * L(i1,i2) = 1/15, where
L(i1,i2) = int_{1>=x1>=...>=xk>=0} prod_{t != i1,i2} x_t dx  (exact rational iterated integral).
Also X_k := 2^k (k-2)! sum_i (k-i) I_i = 2/3 (Theorem 4 of ANS-236) as a control."""
from fractions import Fraction as F
from math import factorial, comb
def simplex_int(expo):
    # integrate x_k first: poly in current variable as dict power->coef
    k=len(expo); poly={0:F(1)}
    for t in range(k-1,-1,-1):
        # multiply by x^expo[t], integrate 0..x_{t-1}
        poly={p+expo[t]+1: c/(p+expo[t]+1) for p,c in poly.items()}
    return sum(poly.values())   # evaluate at x_0 = 1
for k in range(2,26):
    X=sum((k-i)*simplex_int([0 if t==i-1 else 1 for t in range(k)]) for i in range(1,k))*2**k*factorial(k-2)
    Y=None
    if k>=4:
        s=F(0)
        for i1 in range(1,k):
            for i2 in range(i1+1,k-1):
                s+=comb(k-i2,2)*simplex_int([0 if t in (i1-1,i2-1) else 1 for t in range(k)])
        Y=s*2**k*factorial(k-4)
    print(k,"X_k=",X,"Y_k=",Y)
