from math import comb
from fractions import Fraction
def T(n,k):
    if k<0 or k>n: return 0
    return comb(n+k,k)*(n-k+1)//(n+1)
def F(c2,c3,c4):
    a=c2+c3+c4
    return (-1)**c3*comb(a+c2,c3)*T(a-c3,c2)
def V(c2,c3,c4,c5):
    if c5>=2: return 0
    if c5==1: return -F(c2,c3,c4)
    return F(c2,c3,c4)
bad=0;n=0
for c2 in range(0,12):
  for c3 in range(0,12):
    for c4 in range(0,12):
      if c2+c3+c4==0: continue
      s=0
      for x2 in range(c2+1):
        for x4 in range(c4+1):
          if x2==0 and x4==0: continue
          s+=V(c2-x2,x2+c3,c4-x4,x4)
      for x3 in range(1,c3+1):
          s+=V(c2,c3-x3,x3+c4,0)
      n+=1
      if F(c2,c3,c4)!=-s: bad+=1; print(c2,c3,c4,F(c2,c3,c4),-s) if bad<5 else None
print(n,bad)
