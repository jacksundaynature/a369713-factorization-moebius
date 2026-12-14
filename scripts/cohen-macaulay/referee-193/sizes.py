from engine import *
for shape in [(14,),(7,3),(3,3,3)]:
 P=Poset(shape); biggest=[]; seen=set(); ranks=Counter()
 for j in range(len(P.p)):
  for i in bits(P.down[j]&~(1<<j)):
   mask=P.strong_core(P.middle(i,j))
   if mask in seen: continue
   seen.add(mask)
   counts={}
   for z in bits(mask): counts[z]=1+sum(counts[t] for t in bits(P.down[z]&mask&~(1<<z)))
   size=sum(counts.values())
   biggest.append((size,i,j,popcount(mask),P.rank(i,j)))
 print(shape,sorted(biggest,reverse=True)[:10],flush=True)
