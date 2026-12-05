import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
import math
K=int(sys.argv[1])
F,mu=moebius([K])
d={tuple(sorted((v[0] for v in f),reverse=True)):m for f,m in zip(F,mu)}
best=max(d.items(), key=lambda t:abs(t[1]))
print("k",K,"max",best[1],sorted(best[0]))
row=[]
for a in range(0,K//2+1):
    b=K-2*a
    row.append(d[tuple([2]*a+[1]*b)])
print("2^a1^b (a=0..):",row)
row3=[]
for j in range(1,4):
  for a in range(0,(K-3*j)//2+1):
    b=K-3*j-2*a
    if b<0: continue
    row3.append(((j,a,b),d[tuple([3]*j+[2]*a+[1]*b)]))
top=sorted(row3,key=lambda t:-abs(t[1]))[:5]
print("top 3^j2^a1^b:",top)
