"""容量が等しい場合の μ_P(0^,1^) の有限の母関数(査読者 Codex の提案, ANS-284 §6)を実装し、
moebius_table_output.txt(定義の漸化式による全数計算)と照合する。
  B_a(z) = Σ_t S(a,t) (-1)^{t-1} (t-1)! z^t,  G_c(x,z) = Σ_{a<=c} B_a(z) x^a/a!
  μ = -1 + n! Σ_{s=2}^{min(k,n-1)} [x^n z^s] (exp(G_c) - 1 - G_c)"""
from fractions import Fraction
from math import factorial
import sys, re

def stirling2(a,t):
    S=[[0]*(a+1) for _ in range(a+1)]; S[0][0]=1
    for i in range(1,a+1):
        for j in range(1,i+1): S[i][j]=S[i-1][j-1]+j*S[i-1][j]
    return S[a][t]

def mul(P,Q,n):  # dict (i,j)->coef, truncate x-degree n
    R={}
    for (i,j),a in P.items():
        for (k,l),b in Q.items():
            if i+k<=n:
                R[(i+k,j+l)]=R.get((i+k,j+l),0)+a*b
    return R

def mu_formula(n,k,c):
    G={}
    for a in range(1,min(c,n)+1):
        for t in range(1,a+1):
            G[(a,t)]=G.get((a,t),0)+Fraction(stirling2(a,t)*(-1)**(t-1)*factorial(t-1),factorial(a))
    # exp(G)-1-G = Σ_{j>=2} G^j/j!; x-degree >= j so j<=n
    total={}; Gp=dict(G)
    for j in range(2,n+1):
        Gp=mul(Gp,G,n)
        for key,v in Gp.items(): total[key]=total.get(key,0)+v/factorial(j)
    h=min(k,n-1)
    s=sum(total.get((n,s),0) for s in range(2,h+1))
    return -1+factorial(n)*s

if __name__=="__main__":
    ok=bad=0
    for line in open("moebius_table_output.txt"):
        f=line.split()
        n,k,c=map(int,f[:3]); mu=int(f[-1])
        v=mu_formula(n,k,c)
        if v==mu: ok+=1
        else: bad+=1; print("MISMATCH",n,k,c,mu,v)
    print("compared",ok+bad,"ok",ok,"bad",bad)
    for n in (7,8):
        print(n,[(k,c,mu_formula(n,k,c)) for k in range(1,n+1) for c in range(1,n+1) if k*c>=n])
