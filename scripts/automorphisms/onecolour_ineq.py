"""ANS-245 checks for the one-colour inequality.
X(n,a) = # partitions of n into exactly 4 parts having a sub-multiset summing to a
Y(n)   = p3(n-1) = # partitions of n-1 into exactly 3 parts.
(1) p3(m) == round(m^2/12)                                  (m <= 600)
(2) a < n/2:  L(n,a) = p3(n-a)+p3(a)+floor(a/2)*(floor((n-a)/2)-2) > Y(n)  for 27<=n<=NMAX
    a = n/2:  U(n) = p3(n/2) + k(k+1)/2 (k=floor(n/4)) < Y(n)             for 12<=n<=NMAX even
(3) validity of the bounds against exact X:  L <= X (a<n/2),  X <= U (a=n/2), and X != Y,
    by brute-force enumeration for n <= NB.
(4) the real-number reduction: f(n,a)=a(n-a-12)-n+2 > 0 for 27<=n<=NMAX, 2<=a<n/2."""
import sys
NMAX=int(sys.argv[1]); NB=int(sys.argv[2])
def p3_brute(m):
    return sum(1 for x in range(1,m) for y in range(x,m) if m-x-y>=y)
for m in range(0,601):
    assert p3_brute(m)==int((m*m+6)//12), m   # round(m^2/12) = floor((m^2+6)/12)
p3=lambda m: (m*m+6)//12
print("(1) p3 formula ok to 600")
bad=[]
for n in range(27,NMAX+1):
    Y=p3(n-1)
    for a in range(2,(n+1)//2):
        if 2*a==n: continue
        L=p3(n-a)+p3(a)+(a//2)*((n-a)//2-2)
        if not L>Y: bad.append(('L',n,a,L,Y))
        if not a*(n-a-12)-n+2>0: bad.append(('f',n,a))
for n in range(12,NMAX+1,2):
    k=n//4; U=p3(n//2)+k*(k+1)//2
    if not U<p3(n-1): bad.append(('U',n,U,p3(n-1)))
print("(2),(4) failures:",bad[:10])
def four_parts(n):
    for w in range(1,n+1):
        for x in range(w,n+1):
            for y in range(x,n+1):
                z=n-w-x-y
                if z<y: break
                yield (w,x,y,z)
def subsums(p):
    s={0}
    for v in p: s|={u+v for u in s}
    return s
bad3=[]
for n in range(6,NB+1):
    P=[subsums(p) for p in four_parts(n)]; Y=p3(n-1)
    for a in range(2,n//2+1):
        X=sum(1 for s in P if a in s)
        if 2*a<n:
            L=p3(n-a)+p3(a)+(a//2)*((n-a)//2-2)
            if L>X: bad3.append(('L>X',n,a,L,X))
        else:
            k=n//4; U=p3(n//2)+k*(k+1)//2
            if X>U: bad3.append(('X>U',n,a,X,U))
        if n>=13 and X==Y: bad3.append(('X==Y',n,a))
print("(3) n<=%d failures:"%NB,bad3[:10])
