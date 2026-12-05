# Conjecture (peak rule): for w = 6^i 5^j 4^k, a = i+j+k,
#   sum_b mu_N(3^b 2^{a-b}, w) z^b = sum over ballot words (X per even bin, Y per 6, F per 5) of (-y)^{#F} y^{#peaks},
#   y = 1 - z, peak = an X immediately followed by Y or by the end of the word.
import sympy as sp, sys
from sympy.utilities.iterables import multiset_permutations
z=sp.symbols('z'); y=1-z
def pred(i,j,k):
    tot=0
    for w in multiset_permutations(['X']*(i+k)+['Y']*i+['F']*j):
        h=0; ok=True
        for c in w:
            h+= 1 if c=='X' else (-1 if c=='Y' else 0)
            if h<0: ok=False; break
        if not ok: continue
        pk=sum(1 for t,c in enumerate(w) if c=='X' and (t==len(w)-1 or w[t+1]=='Y'))
        tot+= (-y)**w.count('F') * y**pk
    return sp.expand(tot)
ok=bad=0
for l in open(sys.argv[1]):
    a,rest=l.split(' ',1); ijk=eval(rest[:rest.index(')')+1]); row=eval(rest[rest.index(')')+1:])
    P=sp.expand(sum(c*z**b for b,c in enumerate(row)))
    if sp.expand(pred(*ijk)-P)==0: ok+=1
    else: bad+=1; print('FAIL',a,ijk,sp.factor(P),sp.factor(pred(*ijk)))
print('ok',ok,'bad',bad)
