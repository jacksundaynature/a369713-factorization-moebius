# D(n) = M_j * T_mmaa(j), j=n-4, T = sum_{j>=l1>=l2>=l3>=l4>=1} l3*l4 ; compare with n!(n-3)!/(15*2^(n-1))
from fractions import Fraction as F
from math import factorial
def M(j): return F(factorial(j)*factorial(j-1),2**(j-1))
def T(j, w):  # w string over {m,a}; weakly decreasing levels
    # dp over positions: f[l] = sum over choices of first i levels ending at level l
    f={l: (l if w[0]=='a' else 1) for l in range(1,j+1)}
    for c in w[1:]:
        g={}; acc=0
        for l in range(j,0,-1):
            acc+=f[l]; g[l]=acc*(l if c=='a' else 1)
        f=g
    return sum(f.values())
ok=all(M(j)*T(j,'mmaa')==F(factorial(j+4)*factorial(j+1),15*2**(j+3)) for j in range(1,40))
print("D(n)=M_{n-4} T_mmaa(n-4) == n!(n-3)!/(15 2^(n-1)) for n=5..43:",ok)
