# independent check of ANS-245: X(n,a) = # partitions of n into exactly 4 parts having a sub-multiset with sum a
from itertools import combinations
def parts4(n):
    for a in range(1,n+1):
        for b in range(a,n+1):
            for c in range(b,n+1):
                d=n-a-b-c
                if d>=c: yield (a,b,c,d)
def p3(m): return sum(1 for a in range(1,m+1) for b in range(a,m+1) if m-a-b>=b)
assert all(p3(m)==(m*m+6)//12 for m in range(0,301)); print("p3 formula ok m<=300")
def subsums(t):
    s=set()
    for r in (1,2,3):
        for c in combinations(t,r): s.add(sum(c))
    return s
equal={}
for n in range(4,81):
    P=[(t,subsums(t)) for t in parts4(n)]
    Y=p3(n-1)
    for a in range(1,n//2+1):
        X=sum(1 for t,s in P if a in s)
        if a==1: assert X==Y   # (n-1,1): [0,c] ~ V_(n-1)
        if a>=2 and X==Y: equal.setdefault(n,[]).append(a)
        if a>=2 and 2*a<n:
            L=p3(n-a)+p3(a)+(a//2)*((n-a)//2-2)
            assert L<=X,(n,a)
            if n>=27:
                f=a*(n-a)-12*a-n+2; assert f>0 and L>Y,(n,a)
        if a>=2 and 2*a==n:
            k=n//4; assert X<=p3(a)+k*(k+1)//2
            if n>=12: assert X<Y,(n,a)
print("a>=2 with X==Y (4<=n<=80):",equal)
