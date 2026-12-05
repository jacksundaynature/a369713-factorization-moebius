import json, itertools
from math import comb
from fractions import Fraction as Fr
u=[abs(x) for x in json.load(open('seq7ext.json'))[:14]]
def C(n,k): return comb(n,k) if 0<=k<=n else 0
R=range(-2,3)
found=0
for a1,b1,a2,b2,a3,b3 in itertools.product(R,R,R,R,R,R):
  for p,q in [(1,1),(1,2),(1,3),(2,1),(2,3),(3,1),(3,2),(1,0),(0,1)]:
    for r,t in [(0,1),(1,1),(1,2),(2,1),(3,1),(3,2),(2,3),(1,3)]:
      vals=[]
      ok=True
      for m in range(0,12):
        sm=Fr(0)
        for k in range(-3,2*m+6):
          den=(p*k+q)*(r*m+t)
          term=C(m+a1,k+b1)*C(m+a2,k+b2)*C(m+k+a3,k+b3)
          if term==0: continue
          if den==0: ok=False;break
          sm+=Fr(term,den)
        if not ok: break
        vals.append(sm)
      if not ok: continue
      # allow overall shift of index by 0 or 1 and constant scale
      for sh in (0,1,2):
        tgt=u[sh:sh+12]
        if vals[1]==0 or tgt[1]==0: continue
        sc=Fr(tgt[3])/vals[3] if vals[3] else None
        if sc and all(vals[i]*sc==tgt[i] for i in range(len(tgt))):
          print("FOUND",a1,b1,a2,b2,a3,b3,"den",(p,q),(r,t),"shift",sh,"scale",sc); found+=1
print("done",found)
