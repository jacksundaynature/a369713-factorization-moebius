"""Replay the row-four sign certificate using only rational arithmetic."""
import json
from fractions import Fraction as F


def trim(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    return p


def mul(p,q):
    out=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return trim(out)


def sub(p,q):
    out=list(p)+[F(0)]*max(0,len(q)-len(p))
    for i,c in enumerate(q):out[i]-=c
    return trim(out)


def remainder(p,q):
    p=trim(p)
    while len(p)>=len(q):
        n=len(p)-len(q)
        c=p[-1]/q[-1]
        for j,v in enumerate(q):p[n+j]-=c*v
        p=trim(p)
    return p


def imul(a,b):
    vals=[u*v for u in a for v in b]
    return min(vals),max(vals)


def evaluate(p,iv):
    out=(F(0),F(0))
    for c in reversed(p):
        lo,hi=imul(out,iv)
        out=(lo+c,hi+c)
    return out


c=json.load(open('row4_sign_certificate185.json'))
P=list(map(F,c['P']))
J=list(map(F,[1,-5,-16,7,17,-8,-2,1]))
J4=[F(0)]*29
for i,v in enumerate(J):J4[4*i]=v
B=[F(1)]
for factor in [[1,-1]]+[[1,1]]*4+[[1,0,0,0,1]]+[[1,0,-1,0,-1]]*2+[[1,0,0,0,-3,0,0,0,-1,0,0,0,1]]:
    B=mul(B,list(map(F,factor)))
Q=mul(B,J4)
assert Q==c['Q']
A=[F(0)]*28
for item in c['residues']:
    for i,v in enumerate(item['scaled_A_coefficients']):A[4*i+item['r']]=F(v,2030625)
assert not remainder(sub(P,mul(B,A)),J4)
intervals=[tuple(map(F,z)) for z in c['root_intervals']]
for i,(l,h) in enumerate(intervals):
    assert l<h and (i==0 or intervals[i-1][1]<l)
    jl=evaluate(J,(l,l))[0]
    jh=evaluate(J,(h,h))[0]
    assert jl*jh<0
assert len(intervals)==7
rl,rh=intervals[3]
R=F(2,3)
t=R**4
assert 0<rl<rh<F(1,7)<t
lower=F(1)
for l,h in intervals:
    if h<0:l,h=-h,-l
    distance=l-t if l>t else t-h
    assert distance>0
    lower*=distance
M=sum(abs(v)*R**i for i,v in enumerate(P))/((1-R)**5*(1-R**4)*(1-R**2-R**4)**2*(1-3*R**4-R**8-R**12)*lower)
assert M==F(c['M_bound']) and M<10**8
den=evaluate([0]+[-i*J[i] for i in range(1,len(J))],(rl,rh))
assert den[0]>0
for r in range(4):
    ar=[(-1)**r*A[4*i+r] for i in range(7)]
    lo,hi=evaluate(ar,(rl,rh))
    assert lo/den[1]>F(1,10)
    assert [str(lo/den[1]),str(hi/den[0])]==c['residues'][r]['amplitude_bounds']
assert F(1,10)*R**3*F(112,81)**100>10**8
values=[]
for n in range(400):
    values.append((P[n] if n<len(P) else F(0))-sum(Q[j]*values[n-j] for j in range(1,min(n,len(Q)-1)+1)))
assert all((-1)**a*values[a]>0 for a in range(19,400))
assert all((-1)**a*values[a]<0 for a in range(4,19))
print('PASS: rational identity, seven root isolations, four positive amplitudes, contour bound, and all 381 finite signs')
