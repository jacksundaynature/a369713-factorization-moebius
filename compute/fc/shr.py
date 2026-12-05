import sys, itertools
sys.setrecursionlimit(100000)
exec(open('red.py').read().split("bad=cnt=0")[0])
for a in (2,3):
  for w in itertools.combinations_with_replacement([6,5,4],a):
    w=P(*w)
    row=[muN(P(*([3]*b+[2]*(a-b))),w) for b in range(a+1)]
    sh1=[muN((2,)*a,P(*[x-(1 if j==i else 0) for j,x in enumerate(w)])) for i in range(a)]
    print(w,"mu(3^b2^(a-b),w):",row," f(w-e_i):",sh1, " sum:",sum(sh1))
