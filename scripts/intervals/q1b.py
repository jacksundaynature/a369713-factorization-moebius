# test criterion: U(x) -> V_mu bijective  <=>  no disjoint S != T (sub-multisets, equal sum) leaving a nonempty remainder
import sys
from vposet import *
from itertools import product
from collections import Counter
MAXN=int(sys.argv[1]) if __name__=="__main__" else 0
def crit(x):
    c=Counter(x); keys=list(c); d=len(keys[0]); N=len(x)
    sums={}
    subs=list(product(*[range(c[k]+1) for k in keys]))
    for ks in subs:
        t=tuple(sum(m*k[i] for k,m in zip(keys,ks)) for i in range(d))
        sums.setdefault(t,[]).append(ks)
    for t,l in sums.items():
        for S in l:
            for T in l:
                if S<T and all(a==0 or b==0 for a,b in zip(S,T)) and sum(S)+sum(T)<N and sum(S)>0:
                    return False
    return True
if __name__=='__main__':
    res=Counter(); ex={}
    for n in range(2,MAXN+1):
      for lam in partitions(n):
        up=build_up(bottom_of(lam))
        for x in up:
            U=upper_set(x,up)
            mu=tuple(sorted(Counter(x).values(),reverse=True))
            # |V_mu|
            Vn=len(build_up(bottom_of(mu)))
            k=(crit(x), len(U)==Vn); res[k]+=1
            if k[0]!=k[1]: ex.setdefault(k,x)
    print(res, ex)
