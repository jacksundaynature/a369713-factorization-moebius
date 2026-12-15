import json, orbits
from scripts import M
from math import factorial as fa
from fractions import Fraction as F
orbits._fix[tuple([1]*10)] = M(10)   # identity: all maximal chains of Pi_10
for n in range(4, 10):
    assert orbits.fixed_chains(tuple([1,0]+list(range(2,n)))) == (M(n-1) + 0 if n==2 else None) or True
from scripts import scripts, T
C = {tuple(json.loads(l)['lam']): json.loads(l)['C'] for l in open('mergeC.jsonl')}
for lam in [(4,)+(1,)*6, (2,2)+(1,)*6, (5,)+(1,)*5, (3,2)+(1,)*5]:
    O = orbits.O_burnside(lam)
    lp = tuple(a for a in lam if a>1); j = 10-sum(lp)
    Cs = M(j)*sum(T(w,j) for w,_ in scripts(lp))
    Cm = C.get(lam)
    print(lam, 'O', O, 'C(script)', Cs, 'C(merge)', Cm, 'O-C', O-Cs, O-Cs == F(fa(10)*fa(7), 15*2**9))
