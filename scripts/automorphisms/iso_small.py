"""Is the lower interval of coatom (a, n-a) in V_(n) isomorphic to V_(n-1)?"""
from vposet import build, Graph, search, individualize
def sub(el, dn, rk, top):
    s={top}; st=[top]
    while st:
        x=st.pop()
        for y in dn[x]:
            if y not in s: s.add(y); st.append(y)
    s=sorted(s); m={v:i for i,v in enumerate(s)}
    down=[[m[y] for y in dn[v]] for v in s]
    up=[[] for _ in s]
    for i,ds in enumerate(down):
        for j in ds: up[j].append(i)
    return up, down, [rk[v] for v in s], m[top]
def iso(P, Q):
    (u1,d1,r1,t1),(u2,d2,r2,t2)=P,Q
    if len(u1)!=len(u2): return False
    n1=len(u1)
    up=u1+[[x+n1 for x in l] for l in u2]; dn=d1+[[x+n1 for x in l] for l in d2]
    rk=r1+r2; G=Graph(up,dn)
    return search(G, individualize(rk,t1), individualize(rk,t1+n1)) is not None if False else \
           search(G, individualize(rk,t1), individualize(rk,t2+n1)) is not None
for n,a in [(7,2),(7,3),(8,3),(9,4),(10,3),(12,5)]:
    el,idx,up,dn,rk=build((n,)); c=idx[tuple(sorted(((a,),(n-a,))))]
    el2,idx2,up2,dn2,rk2=build((n-1,)); 
    P=sub(el,dn,rk,c); Q=sub(el2,dn2,[r+0 for r in rk2],idx2[((n-1,),)])
    print(n,a,"isomorphic to V_(n-1):",iso(P,Q))
