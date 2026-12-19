"""k 種 × c 包から n 包を焚く(名の分からない香)。最も起こりやすい図の型を全数で求め、
定理「最尤の型 = n を min(n,k) 個にできるだけ均等に分けた型」と照合。"""
from kumiko_core import int_partitions, falling
from fractions import Fraction
def prob_type_each(lam,k,c):
    r=len(lam); num=falling(k,r)
    for a in lam: num*=falling(c,a)
    return num
bad=0; tot=0
for k in range(1,11):
    for c in range(1,11):
        for n in range(1,k*c+1):
            if n>14: break
            vals={lam:prob_type_each(lam,k,c) for lam in int_partitions(n)}
            mx=max(vals.values()); arg=[l for l,v in vals.items() if v==mx]
            r=min(n,k); q,s=divmod(n,r); bal=tuple([q+1]*s+[q]*(r-s))
            tot+=1
            if arg!=[bal]: bad+=1; print("mismatch",k,c,n,arg,bal)
print("cases",tot,"mismatch",bad)
