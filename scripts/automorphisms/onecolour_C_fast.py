"""One colour, coranks 0..2 only (partitions with <= 4 parts), n up to N.
Checks: for every a in [2, n/2], the triple (#2-part, #3-part, #4-part partitions
of n with a sub-multiset summing to a) differs from (#1,#2,#3-part partitions of n-1).
Also records whether the corank-2 count is strictly larger."""
import sys
def kparts(n,k,m=None):
    if m is None: m=n
    if k==0:
        if n==0: yield ()
        return
    for x in range(min(n,m),0,-1):
        if x*k < n: break
        for r in kparts(n-x,k-1,x): yield (x,)+r
def subsums(p):
    s={0}
    for x in p: s|={y+x for y in s}
    return s
N=int(sys.argv[1]); fails=[]; notlarger=[]
for n in range(6,N+1):
    ref=[sum(1 for _ in kparts(n-1,k)) for k in (1,2,3)]
    lists={k:[subsums(p) for p in kparts(n,k)] for k in (2,3,4)}
    for a in range(2,n//2+1):
        cnt=[sum(1 for s in lists[k] if a in s) for k in (2,3,4)]
        if cnt==ref: fails.append((n,a))
        if cnt[1]==ref[1] and cnt[2]<=ref[2]: notlarger.append((n,a,cnt,ref))
print("N=",N,"fails:",fails[:20],"corank1-equal-but-corank2-not-larger:",notlarger[:10])
