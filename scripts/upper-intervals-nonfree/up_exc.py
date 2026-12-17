"""Exceptional block multisets of Theorem 2.11 (paper 5): four blocks, three different ones.

For each representative the program counts the automorphisms of the upper interval and the
multiplicity-preserving bijections of the blocks that keep the relations R(W), and it compares
every two representatives. Result: apart from equal classes, only family A (u != 2v) and
family B (w != 3v) have isomorphic upper intervals, without such a bijection.
Standard library only; a second or so.
"""
from itertools import permutations
def add(a,b): return tuple(p+q for p,q in zip(a,b))
def up(W):
    lv=[{tuple(sorted(W))}]; cov={}
    while len(next(iter(lv[-1])))>1:
        nx=set()
        for P in lv[-1]:
            c=set()
            for i in range(len(P)):
                for j in range(i+1,len(P)):
                    c.add(tuple(sorted([P[k] for k in range(len(P)) if k not in(i,j)]+[add(P[i],P[j])])))
            cov[P]=c; nx|=c
        lv.append(nx)
    for P in lv[-1]: cov[P]=set()
    return lv,cov
def isos(A,B):
    la,ca=A; lb,cb=B
    if [len(l) for l in la]!=[len(l) for l in lb]: return []
    res=[]
    
    els=[p for l in la for p in sorted(l)]; dn={p:[q for q in els if p in ca[q]] for p in els}
    dnb={}
    for l in lb:
        for p in l: dnb[p]=frozenset(q for m in lb for q in m if p in cb[q])
    lev={p:i for i,l in enumerate(la) for p in l}
    def rec(i,m,used):
        if i==len(els): res.append(dict(m)); return
        p=els[i]; need=frozenset(m[q] for q in dn[p])
        for q in lb[lev[p]]:
            if q not in used and dnb[q]==need:
                m[p]=q; used.add(q); rec(i+1,m,used); used.discard(q); del m[p]
    rec(0,{},set()); return res
def rels(W):
    n=len(W); z=tuple(0 for _ in W[0]); r=set()
    def part(i,s,t,S,T):
        if i==n:
            if S and T and len(S)+len(T)<n and s==t: r.add((tuple(sorted(S)),tuple(sorted(T))))
            return
        part(i+1,s,t,S,T); part(i+1,add(s,W[i]),t,S+(W[i],),T); part(i+1,s,add(t,W[i]),S,T+(W[i],))
    part(0,z,z,(),()); return r
def good(W,V):
    tw=sorted(set(W)); tv=sorted(set(V)); out=[]
    if len(tw)!=len(tv): return out
    rw,rv=rels(W),rels(V)
    for p in permutations(tv):
        d=dict(zip(tw,p))
        if sorted(d[w] for w in W)!=sorted(V): continue
        if {(tuple(sorted(d[a] for a in S)),tuple(sorted(d[a] for a in T))) for S,T in rw}==rv: out.append(d)
    return out
if __name__=="__main__":
    v=(0,1);u=(1,0)
    L={'C {u+v,u+v,u,v}':[(1,1),(1,1),u,v],'C u=2v':[(0,3),(0,3),(0,2),(0,1)],'A {u,v,v,u+v}':[u,v,v,(1,1)],'A v=2u':[(1,0),(2,0),(2,0),(3,0)],'A=B {v,v,2v,3v}':[(0,1),(0,1),(0,2),(0,3)],'B {w,v,v,2v}':[u,v,v,(0,2)],'B w=4v':[(0,4),(0,1),(0,1),(0,2)],'B v=2w':[(0,1),(0,2),(0,2),(0,4)]}
    keys=list(L); U={k:up(L[k]) for k in keys}
    for k in keys:
        print(k,'size',sum(map(len,U[k][0])),'Aut',len(isos(U[k],U[k])),'block bijections',len(good(L[k],L[k])))
    for i,a in enumerate(keys):
        for b in keys[i+1:]:
            n=len(isos(U[a],U[b]));
            if n or good(L[a],L[b]): print(a,'~',b,'isos',n,'bijections',len(good(L[a],L[b])))
