import math,json,random
from fractions import Fraction
random.seed(201)
N=24;A=16
p=[[0]*(A+1) for _ in range(A+1)];p[0][0]=1
for a in range(1,A+1):
 for k in range(1,a+1):p[a][k]=p[a-1][k-1]+(p[a-k][k] if a>=k else 0)
T={a:[[sum(p[q][k-r]*math.comb(a-q+r-1,r-1) for q in range(k-r,a+1)) if 0<=k-r<=a else 0 for r in range(1,N+1)] for k in range(N+a+1)] for a in range(1,A+1)}
inputs=[]
for r in range(N):inputs.append([int(i==r) for i in range(N)])
for rat in [Fraction(1,10000),Fraction(1,100),Fraction(1,2),Fraction(1),Fraction(2),Fraction(100)]:inputs.append([rat.numerator**i*rat.denominator**(N-1-i) for i in range(N)])
for _ in range(200):
 ratios=sorted([random.randint(1,100) for i in range(N-1)],reverse=True)
 # Ratios r/10 give an exact integer LC sequence after common scaling.
 x=[10**(N-1)]
 for i,r in enumerate(ratios):x.append(x[-1]*r//10)
 # Division is exact at this stage, because enough factors of 10 remain.
 assert all(x[i]**2>=x[i-1]*x[i+1] for i in range(1,N-1))
 inputs.append(x)
for a in range(1,A+1):
 for x in inputs:
  y=[sum(c*v for c,v in zip(row,x)) for row in T[a]]
  bad=[k for k in range(2,len(y)-1) if y[k]**2<y[k-1]*y[k+1]]
  if bad:
   print('failure',a,'input',x,'k',bad[0],'triple',y[bad[0]-1:bad[0]+2]);break
 else:print('passes',a,len(inputs))
