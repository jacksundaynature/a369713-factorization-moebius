"""名で答える組香の当たり数。真の語 w(内容 m)に対し、答え τ を
 (A) 内容 m の語から一様に選ぶ、(B) 各文字 card 枚までの札で作れる語から一様に選ぶ、
 ときの当たり数の分布。包除の公式と全数を照合。"""
from kumiko_core import *
from itertools import product
from math import prod

def words_with_caps(n, caps):
    """長さ n、文字 i を caps[i] 回まで使う語の数 = n! [x^n] prod e_{caps_i}(x)"""
    poly=[Fraction(1)]+[Fraction(0)]*n
    for c in caps: poly=poly_mul(poly,trunc_exp(c,n),n)
    return poly[n]*factorial(n)

def words_with_content(n, m):
    if sum(m)!=n or min(m,default=0)<0: return 0
    return factorial(n)//prod(factorial(x) for x in m)

def hit_poly(m, caps=None):
    """Σ_τ y^{hits}: 包除。S = 当てると決めた位置の集合、s_i = S のうち真が i の位置数。
    係数 (y-1)^{|S|} × (残り位置に入る答えの数)。戻り値: 当たり数 j -> 答えの数"""
    n=sum(m); k=len(m)
    # sum over s <= m: prod C(m_i,s_i) * (y-1)^{|s|} * R(s)
    from itertools import product as P
    coeff=[0]*(n+1)  # polynomial in t=(y-1)
    for s in P(*[range(x+1) for x in m]):
        mult=prod(comb(m[i],s[i]) for i in range(k))
        if caps is None:
            R=words_with_content(n-sum(s),[m[i]-s[i] for i in range(k)])
        else:
            R=words_with_caps(n-sum(s),[caps[i]-s[i] for i in range(k)])
        coeff[sum(s)]+=mult*R
    # expand in y: (y-1)^j = sum_i C(j,i) y^i (-1)^{j-i}
    out=[0]*(n+1)
    for j,c in enumerate(coeff):
        for i in range(j+1):
            out[i]+=c*comb(j,i)*(-1)**(j-i)
    return [int(x) for x in out]

def brute(m, caps=None):
    n=sum(m); k=len(m)
    w=[i for i in range(k) for _ in range(m[i])]
    out=[0]*(n+1)
    for t in product(range(k),repeat=n):
        cnt=Counter(t)
        if caps is None:
            if any(cnt[i]!=m[i] for i in range(k)): continue
        else:
            if any(cnt[i]>caps[i] for i in range(k)): continue
        out[sum(a==b for a,b in zip(t,w))]+=1
    return out

if __name__=="__main__":
    for m,caps in [((2,2,1),None),((2,2,1),(2,2,2)),((3,3,1),None),((2,2,2,1),(2,2,2,2)),((3,3,3,1),None),((3,3,3,1),(3,3,3,3))]:
        h=hit_poly(m,caps)
        b=brute(m,caps) if len(m)**sum(m)<2e6 else None
        print(m,caps,h,'brute ok' if b==h else ('brute' ,b))
