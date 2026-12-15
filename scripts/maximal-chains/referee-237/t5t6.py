# Referee checks for ANS-238 (T5, T6). Standard library only.
import json, sys
from fractions import Fraction as F
from math import comb, factorial as fa
from collections import defaultdict
from scripts import T, M
import orbits

def vadd(a,b): return tuple(x+y for x,y in zip(a,b))
def is_atom(v): return sum(v)==1

def type_sums(lamp):
    """Forward DP over pure states. Returns {w: (N_w, sum of orb over scripts of type w)}.
    Orbit factors: referee's lemma (non-atom block choices)."""
    r=len(lamp); units=[]
    for c,m in enumerate(lamp): units+=[tuple(1 if i==c else 0 for i in range(r))]*m
    front={tuple(sorted(units)): {'': (1,1)}}
    k=sum(lamp); done={}
    for step in range(k):
        nf=defaultdict(lambda: defaultdict(lambda: [0,0]))
        for x,wd in front.items():
            cnt={}
            for v in x: cnt[v]=cnt.get(v,0)+1
            vs=sorted(cnt); moves=[]
            for u in vs:
                y=list(x); y.remove(u); moves.append((tuple(y),'a',1 if is_atom(u) else cnt[u]))
            for a in range(len(vs)):
                for b in range(a,len(vs)):
                    u,v=vs[a],vs[b]
                    if u==v and cnt[u]<2: continue
                    y=list(x); y.remove(u); y.remove(v); y.append(vadd(u,v))
                    f=(1 if is_atom(u) else comb(cnt[u],2)) if u==v else (1 if is_atom(u) else cnt[u])*(1 if is_atom(v) else cnt[v])
                    moves.append((tuple(sorted(y)),'m',f))
            for y,e,f in moves:
                for w,(n0,o0) in wd.items():
                    d=nf[y][w+e]; d[0]+=n0; d[1]+=o0*f
        front={y:{w:tuple(v) for w,v in d.items()} for y,d in nf.items()}
    return front[()]

def AB(lp):
    A=sum(3*comb(a,4) for a in lp)
    B=sum(comb(lp[i],2)*comb(lp[t],2) for i in range(len(lp)) for t in range(i+1,len(lp)))
    return A,B

def lead(vals):
    xs=[F(x) for x,_ in vals]; ys=[F(y) for _,y in vals]
    for lev in range(1,len(xs)):
        ys=[(ys[i+1]-ys[i])/(xs[i+lev]-xs[i]) for i in range(len(ys)-1)]
    return ys[0]

if __name__=="__main__":
    part=sys.argv[1]
    if part=='c2':
        shapes=[(4,),(2,2),(5,),(3,2),(6,),(4,2),(3,3),(2,2,2),(7,),(5,2),(4,3),(3,2,2),(8,),(6,2),(5,3),(4,4),(4,2,2),(3,3,2),(2,2,2,2)]
        for lp in shapes:
            ts=type_sums(lp); k=sum(lp)
            dw={w:o-n for w,(n,o) in ts.items() if o!=n}
            d=2*k-2
            # check degree bound: polynomial of degree <= 2k-2 -> highest differences
            vals=[(j,sum(c*T(w,j) for w,c in dw.items())) for j in range(1,d+3)]
            # degree check: (d+1)-th divided difference must vanish
            assert lead(vals)==0
            c2=lead(vals[:d+1])*2**k
            pr=1
            for a in lp: pr*=fa(a)
            A,B=AB(lp)
            print(lp,'c2',c2,'(8A+4B)/(15 prod)',F(8*A+4*B,15*pr),c2==F(8*A+4*B,15*pr),flush=True)
    if part=='num':
        for lp in [(4,2),(3,3),(2,2,2),(6,)]:
            ts=type_sums(lp); k=sum(lp); pr=1
            for a in lp: pr*=fa(a)
            A,B=AB(lp); tgt=F(8*A+4*B,15*pr)
            row=[]
            for n in [20,80,320]:
                j=n-k
                omc=M(j)*sum((o-nn)*T(w,j) for w,(nn,o) in ts.items())
                row.append(float(F(omc*n*n,M(n))))
            print(lp,'n^2(O-C)/M_n at n=20,80,320:',[round(x,5) for x in row],'target',float(tgt),flush=True)
    if part=='burn':
        # script-based O,C vs Burnside O and merge C for small j (independent check of the orbit formula)
        from mergeC import C as Cm
        for lp in [(4,2),(3,3),(2,2,2),(6,)]:
            ts=type_sums(lp); k=sum(lp)
            for j in range(1,10-k+1):
                lam=lp+(1,)*j
                Cs=M(j)*sum(nn*T(w,j) for w,(nn,o) in ts.items())
                Os=M(j)*sum(o*T(w,j) for w,(nn,o) in ts.items())
                print(lam,'C',Cs==Cm(lam),'O',Os==orbits.O_burnside(lam),'O-C',Os-Cs,flush=True)
