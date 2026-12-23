# ANS-350 Sec.3.7 check. (a) independent: collisions in U(T) from the definition only (multiset partitions and sums)
from itertools import combinations
from collections import Counter
def mparts(ms):                       # multiset partitions of a sorted tuple, as sorted tuples of sorted tuples
    ms=tuple(sorted(ms))
    if not ms: yield ();return
    h=ms[0];rest=ms[1:];seen=set()
    for k in range(len(rest)+1):
        for idx in combinations(range(len(rest)),k):
            B=(h,)+tuple(rest[i] for i in idx)
            if B in seen: continue
            seen.add(B);R=list(rest)
            for i in sorted(idx,reverse=True): R.pop(i)
            for q in mparts(R): yield tuple(sorted((B,)+q))
def sumfree(T):
    S=set()
    for k in range(2,len(T)+1):
        for c in combinations(T,k): S.add(sum(c))
    return not (S&set(T))
for T in ([2,2,2,2,3,3],[3,3,3,3,4,5]):
    P=set(mparts(T));byval={}
    for F in P: byval.setdefault(tuple(sorted(sum(g) for g in F)),[]).append(F)
    col=[v for v in byval.values() if len(v)>1]
    print(T,'sumfree',sumfree(T),'formal',len(P),'values',len(byval),'collisions',[[tuple(g for g in F if len(g)>1) for F in v] for v in col])
# (b) rank profiles: V_T (formal), formal down-set of R (union of partitions of its members), and U(T) for given values
from itertools import product
def rk(F): return sum(len(g)-1 for g in F)
def prof(S): c=Counter(rk(F) for F in S);return [c[k] for k in range(max(c)+1)]
def formal_down(R):
    return {tuple(sorted(sum(ps,()))) for ps in product(*[list(mparts(m)) for m in R])}
a,b,c_,p,q,r='a','b','c','p','q','r'
for name,T,R in (('a4b2',[a]*4+[b]*2,[(p,p),(p,p,p,q,q)]),('a4bc',[a]*4+[b,c_],[(p,p),(p,p,p,q,r)]),('a5b',[a]*5+[b],None)):
    print(name,'V_T',prof(set(mparts(T))),'down R',prof(formal_down(R)) if R else '-')
for T in ([2,2,2,2,3,3],[3,3,3,3,4,5]):
    vals={tuple(sorted(sum(g) for g in F)):rk(F) for F in mparts(T)};c=Counter(vals.values());print(T,'U(T) profile',[c[k] for k in range(6)])
