"""F(c) = {π ∈ Π_n : ブロックの大きさが容量 c に単射で入る} の凸性を型(整数分割)の水準で判定。
π ≤ ρ ≤ τ は型でいえば「ρ の各部分を割る = π」「ρ の部分を併せる = τ」なので、
F(c) が凸でない ⇔ 入らない型 β で、割った型と併せた型のどちらにも入るものがある。"""
from kumiko_core import int_partitions, fits
import itertools, sys, functools

@functools.lru_cache(None)
def refinements(beta):
    # 各部分を独立に整数分割
    out=set()
    for combo in itertools.product(*[list(int_partitions(b)) for b in beta]):
        out.add(tuple(sorted(sum(combo,()),reverse=True)))
    return frozenset(out)

def set_partitions_idx(k):
    from kumiko_core import set_partitions
    return list(set_partitions(range(k)))

@functools.lru_cache(None)
def coarsenings(beta):
    out=set()
    for p in set_partitions_idx(len(beta)):
        out.add(tuple(sorted((sum(beta[i] for i in b) for b in p),reverse=True)))
    return frozenset(out)

def convex(caps,n):
    caps=tuple(sorted(caps,reverse=True))
    for beta in int_partitions(n):
        if fits(beta,caps): continue
        if any(fits(a,caps) for a in refinements(beta)) and any(fits(g,caps) for g in coarsenings(beta)):
            return False, beta
    return True, None

if __name__=="__main__":
    N=int(sys.argv[1])
    for n in range(1,N+1):
        bad=[]; tot=0
        for k in range(1,n+1):
            for caps in itertools.combinations_with_replacement(range(1,n+1),k):
                if sum(caps)<n: continue
                caps=tuple(sorted(caps,reverse=True)); tot+=1
                ok,b=convex(caps,n)
                if not ok: bad.append((caps,b))
        print("n",n,"caps",tot,"nonconvex",len(bad))
        if n<=6:
            for x in bad: print("   ",x)
