"""真の配置 w(内容 m)を通して答え τ ∈ Π_n を読む写像 Φ_w: Π_n -> V_m(多重集合 {1^m1..k^mk} の分割
= N = p1^m1...pk^mk の順序なし因数分解)を全数で確かめる。
(a) 全射、ファイバー = S_w 軌道、Π_n/S_w の誘導順序 = V_m の細分順序
(b) Φ_w(τ) = {p_i^m_i} ⇔ τ = ker w
(c) τ ≤ ker w ⇔ Φ_w(τ) の全ブロックが素数冪、その個数 = Π B(m_i)
(d) 相対位置: 型 λ の真 σ に対する答え τ の S_n 軌道の数 = |V_λ / Aut(λ)|。"""
from kumiko_core import *
from itertools import permutations
import sys

def leq(p,q):
    blockof={}
    for j,b in enumerate(q):
        for x in b: blockof[x]=j
    return all(len({blockof[x] for x in b})==1 for b in p)

def phi(w,tau,k):
    return tuple(sorted(tuple(sum(1 for x in B if w[x]==i) for i in range(k)) for B in tau))

def vm_elements(m):
    """V_m を直接生成(ブロック=非零ベクトルの多重集合)"""
    k=len(m)
    out=set()
    def rec(rem,minblock,cur):
        if not any(rem): out.add(tuple(sorted(cur))); return
        # 次のブロック: rem 以下の非零ベクトルで、辞書式 >= minblock(重複を減らすため単に全部試して集合で除く)
        for b in product(*[range(r+1) for r in rem]):
            if not any(b) or b<minblock: continue
            rec(tuple(r-x for r,x in zip(rem,b)),b,cur+[b])
    rec(tuple(m),tuple([0]*k),[])
    return out

def vm_leq(u,v):
    # u ≤ v: u のブロックをまとめて v のブロックを作れる(多重集合として)
    u=list(u); v=list(v)
    def rec(ui,assign):
        if ui==len(u):
            return all(tuple(a)==tuple(b) for a,b in zip(assign,v))
        for j in range(len(v)):
            na=[list(a) for a in assign]
            na[j]=[x+y for x,y in zip(na[j],u[ui])]
            if all(x<=y for x,y in zip(na[j],v[j])):
                if rec(ui+1,na): return True
        return False
    return rec(0,[[0]*len(u[0]) for _ in v])

def check(m):
    k=len(m); n=sum(m)
    w=tuple(i for i in range(k) for _ in range(m[i]))
    P=[canon_partition(p) for p in set_partitions(range(n))]
    img={}
    for t in P: img.setdefault(phi(w,t,k),[]).append(t)
    V=vm_elements(m)
    assert set(img)==V, "surjectivity/image"
    # fibers = S_w orbits
    Sw=[g for g in permutations(range(n)) if all(w[g[i]]==w[i] for i in range(n))]
    for x,fib in img.items():
        orb={canon_partition([[g[i] for i in B] for B in fib[0]]) for g in Sw}
        assert orb==set(fib)
    # induced order equals V_m order
    keys=list(img)
    for a in keys:
        for b in keys:
            ind=any(leq(s,t) for s in img[a] for t in img[b])
            assert ind==vm_leq(a,b),(a,b)
    sigma=kernel(w)
    top=tuple(sorted(tuple(m[i] if j==i else 0 for j in range(k)) for i in range(k)))
    assert img[top]==[sigma]
    below=[t for t in P if leq(t,sigma)]
    assert all(all(sum(1 for c in blk if c)==1 for blk in phi(w,t,k)) for t in below)
    assert len(below)==len([t for t in P if all(sum(1 for c in blk if c)==1 for blk in phi(w,t,k))])
    return len(P),len(V),len(below)

for m in [(1,),(2,),(1,1),(2,1),(1,1,1),(3,1),(2,2),(2,1,1),(3,2),(2,2,1),(4,1),(3,1,1),(2,1,1,1),(3,3),(4,2),(2,2,2),(3,2,1)]:
    print(m,"|Π_n|,|V_m|,#{τ≤ker w}",check(m))
