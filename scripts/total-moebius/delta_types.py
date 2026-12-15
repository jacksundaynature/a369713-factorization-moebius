"""D(lam) = -sum_{cores C, sigma(C)=lam, |C|>=2} delta(C), delta = w - w_E
(w_E = plethystic product of E over blocks).  Group nonzero delta by type
up to permuting colours 2..d (colour 1 = the tripled colour)."""
import sys, itertools
from collections import defaultdict
from fractions import Fraction
import core
from delta import wE
from analyze import E
lam=tuple(int(x) for x in sys.argv[1].split(','))
S=core.Solver(len(lam)); M=S.W((lam,))
grp=defaultdict(list); tot=0
def typ(C):
    d=len(C[0]); best=None
    for p in itertools.permutations(range(1,d)):
        k=tuple(sorted(tuple([v[0]]+[v[i] for i in p]) for v in C))
        if best is None or k<best: best=k
    return best
for C,w in S.w.items():
    if tuple(map(sum,zip(*C)))!=lam or len(C)<2: continue
    dl=w-wE(C)
    if dl: grp[typ(C)].append((dl,w,wE(C))); tot+=dl
for t,l in sorted(grp.items(),key=lambda x:(len(x[0]),x[0])):
    print(t,'count',len(l),'delta',sorted(set(x[0] for x in l)),'w',sorted(set(x[1] for x in l)),'wE',sorted(set(x[2] for x in l)))
print('M',M,'E',E(lam),'D',M-E(lam),'-sum delta',-tot)
