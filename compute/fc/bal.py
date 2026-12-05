import sys
sys.setrecursionlimit(100000)
exec(open('iv.py').read().split("print(mu(P(2,2,1,1,1,1)")[0])
def muN(nu,w):
    k=sum(w); m=k-sum(nu)
    return mu(P(*(list(nu)+[1]*m)),P(*w))
for a in range(1,5):
    print(a,[muN((2,)*a,(v,)*a) for v in range(2,8) if v*a<=24])
