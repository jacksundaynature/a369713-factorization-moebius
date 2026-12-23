"""all reduced non-sum-free pairs with property L, n blocks, values 1..V: is the identity lift sum-free? Checks also Theorem A and
its converse (structural condition => L)."""
import sys,time
from pairs import *
from lift import analyse
n,V,k,K=map(int,sys.argv[1:5]);st=Counter();t0=time.time()
def struct(W,Rs):
    c=Counter(W)
    for R in Rs:
        for t in R:
            if len(t)==1: return False
            for m in range(2,len(t)):
                for g in set(itertools.combinations(t,m)):
                    w=sum(g)
                    if w in c and (T(g+(w,))!=t or c[w]>1): return False
            if sum(t) in c: return False
    return True
for i,W in enumerate(itertools.combinations_with_replacement(range(1,V+1),n)):
    if i%K!=k: continue
    Ws=set(W)
    for y,Rs in realizations_by_y(W).items():
        if len(y)==n or not reduced(y,Rs): continue
        s=struct(W,Rs)
        if n<=6:   # test Theorem A against the full definition
            L=analyse(W,Rs)[0];st['L',L,'struct',s]+=1
        elif not s: st['struct fails']+=1;continue
        if not s: continue
        if sumfree(W,groups(Rs)): st['sum-free']+=1;continue
        L,d,viol,bad=analyse(W,Rs)
        st['nonsf','L' if L else 'struct but not L','lift sum-free' if L and not bad else 'BAD' if L else '-','rank',n-len(y)]+=1
        if L and bad: print("BAD",W,y,Rs,bad,flush=True)
        if not L: print("struct not L",W,y,Rs,flush=True)
print(sys.argv[1:],round(time.time()-t0,1),dict(st),flush=True)
