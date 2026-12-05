"""Independent implementation of the Babson-Hersh lexicographic discrete Morse matching on the
interval [x, (k)] of the partition-refinement poset, cover labels = (-size of the new part, resulting partition).
Partitions are tuples sorted descending; ties are broken by comparing the resulting tuples lexicographically.
For each maximal chain C = (c_0=x < ... < c_n=(k)):
  [i,j] (1<=i<=j<=n-1) is skipped iff the segment c_{i-1}..c_{j+1} is not the lex-min path of [c_{i-1}, c_{j+1}]
  (graded poset: any path between them has the same length; lex-min path = greedy min label among covers <= target).
  MSIs = inclusion-minimal skipped intervals; truncation: J1 = MSI with lowest start; remove ranks <= max(J1) from the
  others, keep the minimal nonempty ones, repeat. Critical iff J's cover 1..n-1; dimension = #J - 1.
Checks: sum over critical chains of (-1)^(#J-1) == mu(x,(k)) (computed independently by Moebius recursion)."""
import sys
from functools import lru_cache
from collections import Counter

def merges(p):
    out={}
    l=len(p)
    for a in range(l):
        if a>0 and p[a]==p[a-1]: continue
        for b in range(a+1,l):
            if b>a+1 and p[b]==p[b-1]: continue
            s=p[a]+p[b]; q=list(p[:a])+list(p[a+1:b])+list(p[b+1:])+[s]
            q=tuple(sorted(q,reverse=True)); out[q]=s
    return out  # cover -> size of new part (unique per cover? a cover could arise from two different pairs with
                 # different new sizes only if same resulting multiset -- impossible: new part size determined? see check)

@lru_cache(None)
def covers(p):
    m=merges(p)
    return tuple(sorted(m.items(), key=lambda it:(-it[1], it[0])))  # label order

@lru_cache(None)
def leq(u,v):
    """u <= v : parts of u can be grouped into blocks summing to the parts of v."""
    if sum(u)!=sum(v): return False
    if len(u)<len(v): return False
    if len(u)==len(v): return u==v
    # bin packing: assign parts of u (largest first) into bins with capacities v, all bins filled exactly
    parts=list(u); caps=list(v)
    def rec(i,caps):
        if i==len(parts): return all(c==0 for c in caps)
        x=parts[i]; seen=set()
        for j,c in enumerate(caps):
            if c>=x and c not in seen:
                seen.add(c); caps[j]-=x
                if rec(i+1,caps): caps[j]+=x; return True
                caps[j]+=x
        return False
    return rec(0,caps)

@lru_cache(None)
def mu(p):
    if len(p)==1: return 1
    # mu(p) = -sum_{q > p} mu(q); up-set via BFS
    up=set(); st=[p]
    while st:
        q=st.pop()
        for c,_ in covers(q):
            if c not in up: up.add(c); st.append(c)
    return -sum(mu(q) for q in up)

def greedy_next(u,v):
    for c,s in covers(u):
        if leq(c,v): return c
    return None

def chains(x):
    path=[x]
    def rec():
        cur=path[-1]
        if len(cur)==1: yield list(path); return
        for c,_ in covers(cur):
            path.append(c); yield from rec(); path.pop()
    yield from rec()

def analyse(C):
    n=len(C)-1
    if n==0: return (True,-1)
    # lexmin[t][j]: whether c_t is greedy-min cover of c_{t-1} below c_{j+1}
    skipped=set()
    for i in range(1,n):
        for j in range(i,n):
            v=C[j+1]
            if any(greedy_next(C[t-1],v)!=C[t] for t in range(i,j+1)):
                skipped.add((i,j))
    msis=[I for I in skipped if not any((J!=I and J[0]>=I[0] and J[1]<=I[1]) for J in skipped)]
    J=[]; cur=sorted(msis)
    covered_to=0
    while cur:
        first=min(cur,key=lambda I:(I[0],I[1])); J.append(first)
        m=first[1]
        nxt=[]
        for I in cur:
            if I==first: continue
            a,b=I
            if b<=m: continue
            nxt.append((max(a,m+1),b))
        nxt=set(nxt)
        cur=[I for I in nxt if not any((K!=I and K[0]>=I[0] and K[1]<=I[1]) for K in nxt)]
    ranks=set()
    for a,b in J: ranks.update(range(a,b+1))
    crit = ranks==set(range(1,n))
    return (crit, len(J)-1)

def canon_tree(x,C):
    # trees for current parts: multiset of (value, canon)
    parts=[(v,str(v)) for v in x]
    for t in range(1,len(C)):
        prev=Counter(C[t-1]); nxt=Counter(C[t])
        new=[v for v in nxt if nxt[v]>prev.get(v,0)]
        # removed values
        rem=Counter(C[t-1]); rem.subtract(Counter(C[t])); rem=[v for v in rem.elements() for _ in [0]]
        rem=[]; d=Counter(C[t-1]); d.subtract(Counter(C[t]))
        for v,c in d.items():
            for _ in range(max(c,0)): rem.append(v)
        s=sum(rem) if len(rem)==2 else None
        if len(rem)==1:  # merging a and b where one of them equals the new value? (a+b = c with c already present) handle generally
            pass
        # generic: the new part s = a+b, removed multiset {a,b} minus overlaps
        # determine a,b from size of created part
        sz=dict(covers(C[t-1]))[C[t]]
        # find a,b with a+b=sz among C[t-1] such that C[t-1]-{a,b}+{sz} = C[t]
        found=None
        for a in set(C[t-1]):
            b=sz-a
            if b<a: continue
            cnt=Counter(C[t-1]); cnt[a]-=1
            if cnt[a]<0: continue
            cnt[b]-=1
            if cnt[b]<0: continue
            cnt[sz]+=1
            if +cnt==Counter(C[t]): found=(a,b); break
        a,b=found
        def take(val):
            cands=sorted([i for i,(v,_) in enumerate(parts) if v==val], key=lambda i: parts[i][1])
            return cands[0]
        ia=take(a); ta=parts[ia][1]; parts.pop(ia)
        ib=take(b); tb=parts[ib][1]; parts.pop(ib)
        node='('+','.join(sorted([ta,tb]))+')'
        parts.append((sz,node))
    return parts[0][1]

def run_x(x):
    crit=0; signed=0; trees=Counter(); maxdesc=0
    for C in chains(x):
        ok,d=analyse(C)
        if not ok: continue
        crit+=1; signed+=(-1)**d if d>=0 else -1
        trees[canon_tree(x,C)]+=1
        sizes=[dict(covers(C[t-1]))[C[t]] for t in range(1,len(C))]
        desc=sum(1 for t in range(1,len(sizes)) if sizes[t]<sizes[t-1])
        maxdesc=max(maxdesc,desc)
    return crit,signed,trees,maxdesc

if __name__=="__main__":
    x=tuple(int(a) for a in sys.argv[1].split(','))
    crit,signed,trees,md=run_x(x)
    print(x,"crit",crit,"signed",signed,"mu",mu(x),"maxm",max(trees.values()) if trees else 0,"maxdesc",md)
