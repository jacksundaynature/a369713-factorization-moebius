"""Is the poset V_lambda determined by its rank vector? (paper 4, open problem 1)
A_k(lambda) = number of multiset partitions of lambda into at most k blocks
            = average over sigma in S_k of prod_i [t^lambda_i] prod_{cycles c} 1/(1-t^c)   (Burnside).
Computed modulo two primes; equal pairs would then be recomputed exactly. Needs numpy.
"""
import sys,time
import numpy as np
from math import factorial
from collections import Counter,defaultdict
PR=(2147483629,2147483587)
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
def isp(p): return all(p%q for q in range(2,int(p**.5)+1))
assert all(isp(p) for p in PR)
def table(k,n):
    rows=[];z=[]
    for c in parts(k):
        a=[1]+[0]*n
        for q in c:
            for e in range(q,n+1): a[e]+=a[e-q]
        rows.append(a); w=1
        for q,m in Counter(c).items(): w*=q**m*factorial(m)
        z.append(w)
    return rows,z
def run(n,K):
    L=list(parts(n)); sig=[() for _ in L]; groups=list(range(1))
    alive=list(range(len(L))); key={i:() for i in alive}; used=0
    for k in range(2,K+1):
        rows,z=table(k,n); vals=[]
        for p in PR:
            M=np.array([[x%p for x in r] for r in rows],dtype=np.int64).T
            w=np.array([pow(x%p,-1,p) for x in z],dtype=np.int64)
            cache={():w}
            def vec(s):
                if s not in cache: cache[s]=vec(s[:-1])*M[s[-1]]%p
                return cache[s]
            v={}
            for i in alive:
                v[i]=int(vec(L[i]).sum()%p)
                if len(cache)>20000: cache.clear(); cache[()]=w
            vals.append(v)
        for i in alive: key[i]+=tuple(v[i] for v in vals)
        g=defaultdict(list)
        for i in alive: g[key[i]].append(i)
        alive=[i for q in g.values() if len(q)>1 for i in q]; used=k
        if not alive: break
    return len(L),used,[L[i] for i in alive]
if __name__=="__main__":
    t=time.time()
    for n in range(2,int(sys.argv[1])+1):
        c,k,a=run(n,n); print(n,"types",c,"| separated by the numbers with at most",k,"blocks | not separated:",a,"| %.0f s"%(time.time()-t),flush=True)
        if time.time()-t>400: break
