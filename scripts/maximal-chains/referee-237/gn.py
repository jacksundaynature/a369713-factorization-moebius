# G_n of ANS-238, counted directly in Pi_n from its definition (referee).
import sys
from functools import lru_cache
from fractions import Fraction as F
from math import factorial as fa
from scripts import M
P=frozenset([0,1]); Q=frozenset([2,3])
def G(n):
    memo0={}; memo1={}
    def ph1(pi):
        if pi in memo1: return memo1[pi]
        bl=list(pi); s=0; b=len(bl)
        for i in range(b):
            for j in range(i+1,b):
                X,Y=bl[i],bl[j]
                touch = X in (P,Q) or Y in (P,Q)
                if not touch:
                    s+=ph1(frozenset(pi-{X,Y})|{X|Y})
                elif {X,Y}=={P,Q}:
                    pass
                else:
                    s+=M(b-1)
        memo1[pi]=s; return s
    def ph0(pi):
        if pi in memo0: return memo0[pi]
        if P in pi and Q in pi:
            r=ph1(pi); memo0[pi]=r; return r
        bl=list(pi); s=0
        for i in range(len(bl)):
            for j in range(i+1,len(bl)):
                U=bl[i]|bl[j]
                # P,Q can still both appear as blocks only if U is P, Q, or disjoint from P|Q
                if U==P or U==Q or not (U & (P|Q)):
                    s+=ph0(frozenset(pi-{bl[i],bl[j]})|{U})
        memo0[pi]=s; return s
    return ph0(frozenset(frozenset([i]) for i in range(n)))
for n in range(4,int(sys.argv[1])+1):
    g=G(n)
    form = F(4*fa(n)*fa(n-3),15*2**(n-1))
    print(n,'G_n',g,'4n!(n-3)!/(15*2^(n-1))',form,g==form,'G_n/4',F(g,4),'G_n/8',F(g,8),flush=True)
