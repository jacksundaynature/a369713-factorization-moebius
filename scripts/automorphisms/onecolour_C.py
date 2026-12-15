"""One colour: compare the lower interval of the coatom (a, n-a), 2<=a<=n/2,
with V_(n-1) (= lower interval of the unit coatom (n-1,1)) by counts of
elements with k parts (rank vectors).  Reports the smallest corank at which
they differ."""
import sys
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def subsums(p):
    s={0}
    for x in p: s|={y+x for y in s}
    return s
N=int(sys.argv[1])
worst=0
for n in range(6,N+1):
    P=list(parts(n)); SS=[subsums(p) for p in P]
    full={}
    for p in parts(n-1): full[len(p)]=full.get(len(p),0)+1
    for a in range(2,n//2+1):
        cnt={}
        for p,s in zip(P,SS):
            if a in s: cnt[len(p)]=cnt.get(len(p),0)+1
        # V_(n-1): rank = (n-1)-len ; corank = len-1.  lower(c): rank=n-len, corank = len-2
        diff=None
        for cor in range(0,n):
            x=full.get(cor+1,0); y=cnt.get(cor+2,0)
            if x!=y: diff=cor; break
        if diff is None: print("NO DIFFERENCE",n,a); continue
        worst=max(worst,diff)
        if diff>=2: print(n,a,"first differing corank",diff, full.get(diff+1),cnt.get(diff+2))
print("max first-differing corank:",worst)
