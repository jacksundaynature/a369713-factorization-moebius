from functools import lru_cache
from ivmu import ivmu
@lru_cache(None)
def f(d,m):
    if m==0: return -1
    if m==1: return 1 if d==0 else 2
    return -f(d+1,m-1)-(f(d-1,m-1) if d>=1 else 0)-(f(d,m-2) if d!=1 else 0)
L=1000
for d in range(0,4):
    pred=[f(d,m) for m in range(11)]
    act=[ivmu((L+d,L)+(1,)*m)[0] for m in range(11)]
    print(d,pred==act,act)
