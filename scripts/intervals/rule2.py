import sys
from rule import lower_poset
from vposet import *
# R empty: {a^2, B} vs V(B+a) for single blocks B with B_a>=2, mass(B)<=7 ; B as shape with marked colour
out={True:[],False:[]}
for n in range(2,8):
  for lam in partitions(n):
    for a in sorted(set(range(len(lam))),key=lambda i:i):
        if lam[a]<2 or (a>0 and lam[a]==lam[a-1]): continue
        A=tuple(2 if t==a else 0 for t in range(len(lam)))
        Bp=tuple(v+(1 if t==a else 0) for t,v in enumerate(lam))
        P=lower_poset([A,lam]); Q=lower_poset([Bp])
        out[P.n==Q.n and isomorphic(P,Q)].append((lam,a,P.n,Q.n))
print('OK',out[True]); print('NG',out[False][:30])
