import sys
from math import factorial
from collections import Counter
exec(open('tchain.py').read().split("mx=0; tot=0")[0])
def ordc(p):
    c=Counter(p); r=factorial(len(p))
    for v in c.values(): r//=factorial(v)
    return r
worst=0; cnt=0
for x in P:
    if x==top or x.count(1)>0 or len(x)<3: continue
    A=A_of(x)
    S=[y for y in up[x] if y!=x and y!=top and y not in up[A]]
    r=sum(ordc(y) for y in S)/ordc(x)
    worst=max(worst,r); cnt+=1
print(K,"ones-free x",cnt,"max sum_surv ord(y)/ord(x)",round(worst,2))
