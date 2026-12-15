import sys, math, core
from fractions import Fraction
from collections import Counter
from analyze import E
def Ev(v):
    lam=tuple(sorted([x for x in v if x],reverse=True)); return E(lam) if sum(lam)>=2 else 1
def binomgen(e,k):
    r=Fraction(1)
    for i in range(k): r=r*(e+i)/(i+1)
    return r
def wE(C):
    r=Fraction(1)
    for v,k in Counter(C).items(): r*=binomgen(Ev(v),k)
    return r
