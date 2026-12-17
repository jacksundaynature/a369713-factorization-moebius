"""Examples of isomorphic and non-isomorphic general intervals [x, y] (paper 5, Section 7.4).
One prime: blocks are positive integers, an element is a multiset of integers, and going up means
adding two entries. The interval is generated from the definition; isomorphism is decided by a
search level by level. Prints the level sizes of both intervals and the answer.
Standard library only; about a second.
"""
from itertools import combinations
def interval(W,y):
    y=tuple(sorted(y)); W=tuple(sorted(W))
    cov={}; 
    def ups(P):
        r=set()
        for i,j in combinations(range(len(P)),2):
            r.add(tuple(sorted([P[k] for k in range(len(P)) if k not in(i,j)]+[P[i]+P[j]])))
        return r
    memo={}
    def below(P):
        if P==y: return True
        if len(P)<=len(y): return False
        if P not in memo: memo[P]=any(below(q) for q in ups(P))
        return memo[P]
    assert below(W)
    lv=[[W]]
    while lv[-1]!=[y]:
        nx=set()
        for P in lv[-1]:
            cov[P]={q for q in ups(P) if below(q)}; nx|=cov[P]
        lv.append(sorted(nx))
    cov[y]=set(); return lv,cov
def iso(A,B):
    la,ca=A; lb,cb=B
    if [len(l) for l in la]!=[len(l) for l in lb]: return False
    els=[p for l in la for p in l]; lev={p:i for i,l in enumerate(la) for p in l}
    dn={p:[q for q in els if p in ca[q]] for p in els}; eb=[p for l in lb for p in l]
    db={p:frozenset(q for q in eb if p in cb[q]) for p in eb}
    ua={p:len(ca[p]) for p in els}; ub={p:len(cb[p]) for p in eb}
    def rec(i,m,u):
        if i==len(els): return True
        p=els[i]; need=frozenset(m[q] for q in dn[p])
        for q in lb[lev[p]]:
            if q not in u and db[q]==need and ub[q]==ua[p]:
                m[p]=q; u.add(q)
                if rec(i+1,m,u): return True
                u.discard(q); del m[p]
        return False
    return rec(0,{},set())
T=[('1^6,2|2,2,4',[1]*6+[2],[2,2,4],[1]*6+[3],[2,2,5]),
('1^5,2,3|2,4,4',[1]*5+[2,3],[2,4,4],[1]*5+[3,4],[2,5,5]),
('1^4,2,2,5|2,4,7',[1]*4+[2,2,5],[2,4,7],[1,1,1,3,3,3,4],[4,5,7]),
('R2',[1]*4+[4],[8],[1]*5+[3],[2,6]),
('chain x (c)',[1,1,1,3,3,4],[2,11],[1,1,1,3,3,6],[2,13]),
('type B',[1,1,3,4,6,6],[7,14],[2,3,3,4,4,5],[7,14])]
for n,a,b,c,d in T:
    A=interval(a,b); B=interval(c,d); print(n,[len(l) for l in A[0]],[len(l) for l in B[0]],iso(A,B))
