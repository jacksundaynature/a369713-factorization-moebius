import json, math, sys
from fractions import Fraction
def mobius(d):
    r=1; p=2
    while p*p<=d:
        if d%p==0:
            d//=p
            if d%p==0: return 0
            r=-r
        p+=1
    return -r if d>1 else r
def E(lam):
    n=sum(lam); g=0
    for x in lam: g=math.gcd(g,x)
    s=Fraction(0)
    for d in range(1,g+1):
        if g%d: continue
        s+=mobius(d)*(-1)**((d-1)*(n//d))*Fraction(math.factorial(n//d), math.prod(math.factorial(x//d) for x in lam))
    s/=n
    assert s.denominator==1
    return (-1)**(n-1)*int(s)
if __name__=="__main__":
  rows=[json.loads(l) for l in open(sys.argv[1])]
  for r in rows:
    lam=tuple(r['shape']); n=r['n']; M=r['M']; e=E(lam)
    print(n, lam, M, e, M-e, 'sign-ok' if M*(-1)**(n-1)>0 else ('ZERO' if M==0 else 'WRONG-SIGN'))
