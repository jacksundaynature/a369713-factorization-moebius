# Prop 4a: which shapes B satisfy floor((d(B)-1)/2) > 2^(|B|-2)  (then V_B is not a multi-block lower interval)
import sys
sys.path.insert(0, '../REQ-257')
from vposet import partitions
from math import prod
for n in range(2, 13):
    ex = [lam for lam in partitions(n) if (prod(e + 1 for e in lam) - 1) // 2 > 2 ** (n - 2)]
    pred = [lam for lam in partitions(n) if max(lam) <= 2 and (lam.count(2) == 0 and n >= 3 or lam.count(2) == 1 and n >= 4 or lam.count(2) == 2 and n >= 6)]
    print(n, 'excluded:', ex, 'matches description:', sorted(ex) == sorted(pred))
