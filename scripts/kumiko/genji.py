"""源氏香: 5 種 x 5 包 = 25 包から 5 包を無作為に焚く(規則は notes.md の出典による)。"""
from kumiko_core import *
from math import log2
import sys
m=(5,)*5; n=5
d=answer_distribution(m,n,())
# 型ごと
bytype=Counter(); cnt=Counter()
for a,p in d.items():
    lam=tuple(sorted(Counter(a).values(),reverse=True))
    bytype[lam]+=p; cnt[lam]+=1
print("patterns",len(d))
for lam in sorted(cnt,key=lambda l:(-len(l),l)):
    print(lam,"num",cnt[lam],"P(type)",bytype[lam],float(bytype[lam]),"P(each)",bytype[lam]/cnt[lam],float(bytype[lam]/cnt[lam]))
H=-sum(float(p)*log2(float(p)) for p in d.values())
print("entropy bits",H,"max log2 52",log2(52))
best=max(d.values()); print("max prob single pattern",best,float(best))
print("sum of squares (同じ図が二人の独立な試行で出る確率)",sum(p*p for p in d.values()))
