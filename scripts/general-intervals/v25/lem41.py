"""(1) ANS-347 9.2: realizations, families, elements. (2) Lemma 4.1 on formal down-sets: for R={J,cJ}+H and f={J,J}+H, every
automorphism g of the poset (down R) maps f to R-T+Q with T=vQ literal members (here R'=R); also the pure-square control. usage: lem41.py"""
import itertools,sys
from collections import Counter,defaultdict
from mixswap import reals,pk,T,minus
def subs(g):
    out={()}
    for v in g: out|={T(s+(v,)) for s in out}
    return out
def down(R):
    out=set()
    for ch in itertools.product(*[pk(g) for g in R]): out.add(T(sum(ch,())))
    return out
def lcovers(f):
    out=set();f=list(f)
    for i,g in enumerate(f):
        rest=f[:i]+f[i+1:]
        if len(g)==2: out.add(T(rest))
        else:
            for v in set(g): out.add(T(rest+[minus(g,(v,))]))
            if len(g)>=4:
                for a in subs(g):
                    b=minus(g,a)
                    if 2<=len(a)<=len(b) : out.add(T(rest+[a,b]))
    return out
def automs(R,limit=50):
    D=down(R);N=sorted(D,key=lambda z:(sum(len(g)-1 for g in z),z));idx={z:i for i,z in enumerate(N)}
    lc=[[idx[w] for w in lcovers(z)] for z in N];uc=[[] for _ in N]
    for i,L in enumerate(lc):
        assert all(0<=j for j in L)
        for j in L: uc[j].append(i)
    def refine(col):
        while True:
            new=[(col[i],T(col[j] for j in lc[i]),T(col[j] for j in uc[i])) for i in range(len(N))]
            ks={k:n for n,k in enumerate(sorted(set(new)))};new=[ks[k] for k in new]
            if len(set(new))==len(set(col)): return new
            col=new
    base=refine([0]*len(N));res=[]
    def search(c1,c2):
        if len(res)>=limit: return
        if len(set(c1))==len(N):
            m={i:c2.index(c1[i]) for i in range(len(N))}
            if all(T(sorted(m[j] for j in lc[i]))==T(sorted(lc[m[i]])) for i in range(len(N))): res.append(m)
            return
        cl=Counter(c1);k=min((v for v in cl if cl[v]>1),key=lambda v:cl[v]);i=c1.index(k)
        for j in [j for j in range(len(N)) if c2[j]==k]:
            a=list(c1);b=list(c2);a[i]=b[j]=max(c1)+1;a,b=refine2(a,b)
            if a is not None: search(a,b)
    def refine2(a,b):
        while True:
            fa=[(a[i],T(sorted(a[j] for j in lc[i])),T(sorted(a[j] for j in uc[i]))) for i in range(len(N))]
            fb=[(b[i],T(sorted(b[j] for j in lc[i])),T(sorted(b[j] for j in uc[i]))) for i in range(len(N))]
            if Counter(fa)!=Counter(fb): return None,None
            ks={k:n for n,k in enumerate(sorted(set(fa)))};na=[ks[k] for k in fa];nb=[ks[k] for k in fb]
            if len(set(na))==len(set(a)): return na,nb
            a,b=na,nb
    search(base,list(base));return N,idx,res
def test(J,c,H,name):
    J=T(J);cJ=T(J+(c,));R=T([J,cJ]+[T(h) for h in H]);f=T([J,J]+[T(h) for h in H])
    N,idx,res=automs(R);ok=0;bad=[]
    for m in res:
        g=N[m[idx[f]]]
        good=any(Counter(g)==Counter(R)-Counter([Tq])+Counter([Q]) for Tq in set(R) for Q in set(R) if len(Tq)==len(Q)+1 and not Counter(Q)-Counter(Tq))
        ok+=good
        if not good: bad.append(g)
    print(name,'|down R|',len(N),'automorphisms',len(res),'Lemma 4.1 form',ok,'failures',len(bad),bad[:2])
if __name__=='__main__':
    W=(31,31,40,40,44,49,49,60,60,60,76,975,1000,1002,1004);y=(120,180,1044,1051,1062,1064);A=reals(W,y)
    F=set()
    for R in A: F|=down([g for g in R if len(g)>1])
    vals={T(list(minus(W,sum(f,())))+[sum(g) for g in f]) for f in F}
    print('9.2: realizations',len(A),'families',len(F),'elements',len(vals));[print('  ',R) for R in sorted(A)]
    test((31,40,49),60,[(44,1000),(60,1002),(60,1004),(76,975)],'9.2 R_K')
    for J,c,H,nm in [((11,13),12,[(8,14),(12,14),(12,16)],'195'),((5,11),8,[(1,8),(2,4),(8,14)],'219a'),((6,8),7,[(5,7),(7,10),(9,9)],'219b'),
                     ((7,11),9,[(6,8),(9,12),(9,13)],'211'),((7,11),9,[(6,8),(9,10),(9,13)],'271')]: test(J,c,H,nm)
    test((1,1),2,[],'control {aa,aab}');test((1,1),2,[(3,4)],'control {aa,aab,cd}')
