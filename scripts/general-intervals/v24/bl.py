"""BL (branch lifting), exhaustive.  For beta:P->P' and every family f in D: a principal lift of f exists  <=>  no A_s={ccc,xe} packs into f for a Delta s with moved mark.
Families = multisets of groups (>=2 entries) packing into a realization; lower covers by Lemma 3.1 of [P5]; candidate f' = the family with value beta q(f) and
lower-cover set = images of the lower covers (unique by 9.41(1), uniqueness of the key is asserted).
All unordered pairs of types of a bucket hI and all beta (isos to the first type, composed with Aut), beta^-1 covered by the bijection check.
usage bl.py rank part nparts seconds which(all: every type with a Delta | unp: buckets with an unprotected t)"""
import sys,csv,pickle,time,random,itertools
from collections import Counter,defaultdict
sys.path.insert(0,'..');sys.setrecursionlimit(200000)
from ref325 import P,T,isos,realiz
SP={}
def sub1(g):
    """lower covers of one member g, as tuples of members"""
    if g in SP: return SP[g]
    if len(g)==2: o={()}
    else:
        o={(g[:i]+g[i+1:],) for i in range(len(g))};n=len(g)
        for m in range(1,1<<(n-1)):
            a=tuple(g[i] for i in range(n) if m>>i&1);b=tuple(g[i] for i in range(n) if not m>>i&1)
            if len(a)>1 and len(b)>1: o.add(T((a,b)))
    SP[g]=o;return o
def lcs(f):
    o=set()
    for i,g in enumerate(f):
        if i and f[i-1]==g: continue
        r=f[:i]+f[i+1:]
        for s in sub1(g): o.add(T(r+s))
    return o
class Dg:
    def __init__(s,W,y):
        s.W,s.y=T(W),T(y);p=s.p=P(W,y);s.E=[Z for L in p.lev for Z in L];s.ix={Z:i for i,Z in enumerate(s.E)}
        top=[T(map(T,R)) for R in realiz(W,y)];lc={};todo=list(top)
        while todo:
            f=todo.pop()
            if f in lc: continue
            lc[f]=lcs(f);todo+=lc[f]
        rk=lambda f:sum(map(len,f))-len(f)
        s.F=sorted(lc,key=lambda f:(rk(f),f));fi={f:i for i,f in enumerate(s.F)}
        s.lc=[tuple(fi[g] for g in lc[f]) for f in s.F]
        def val(f):
            c=Counter(s.W)
            for g in f: c.subtract(g)
            assert min(c.values())>=0
            return s.ix[T(list(c.elements())+[sum(g) for g in f])]
        s.v=[val(f) for f in s.F];s.key={(s.v[i],frozenset(s.lc[i])):i for i in range(len(s.F))};assert len(s.key)==len(s.F)
        assert {s.v[i] for i in range(len(s.F))}==set(range(len(s.E)))
        s.D=[];n=len(s.F)
        for t in p.delta:
            c,x,e=p.normal(t);a=fi[T(((c,c,c),T((x,e))))];up=[False]*n;up[a]=True
            for i in range(a+1,n): up[i]=any(up[j] for j in s.lc[i])
            s.D.append((s.ix[t],s.ix[p.mark[t]],up))
        s.mk={t:m for t,m,_ in s.D};s.nreal=len(top)
def check(A,B,b,n,bad):
    """b: list, beta on indices"""
    mv=[u for t,m,u in A.D if b[m]!=B.mk[b[t]]];N=len(A.F);im=[-1]*N;adm=0
    for i in range(N):
        no=any(u[i] for u in mv);l=[im[j] for j in A.lc[i]];j=-1
        if -1 not in l: j=B.key.get((b[A.v[i]],frozenset(l)),-1)
        im[i]=j;adm+=not no
        if (j>=0)==no: bad.append((len(A.E),A.W,A.y,B.W,B.y,A.F[i],'admissible' if not no else 'not admissible',{A.E[k]:B.E[b[k]] for k in range(len(b)) if A.p.rk[A.E[k]]==1}));n['EXCEPTION']+=1
    inv={v:k for k,v in enumerate(b)};mv2=[u for t,m,u in B.D if inv[m]!=A.mk[inv[t]]]
    ok=[i for i in im if i>=0];adB=[i for i in range(len(B.F)) if not any(u[i] for u in mv2)]
    if sorted(ok)!=adB: n['EXC inverse']+=1;bad.append((len(A.E),A.W,A.y,B.W,B.y,'inverse'))
    n['beta']+=1;n['beta moving a mark']+=bool(mv);n['family cases']+=N;n['admissible']+=adm;n['not admissible']+=N-adm
if __name__=='__main__':
    rk,part,np_,lim,wh=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),sys.argv[5];STAR=int(sys.argv[6]) if len(sys.argv)>6 else 10**9
    D='./';I_=lambda s:T(int(v) for v in s.split(','))
    cl=defaultdict(dict);un=set()
    for q in csv.DictReader(open(D+f'delta{rk}.tsv'),delimiter='\t'):
        cl[q['hI']][q['type']]=(I_(q['W']),I_(q['y']))
        if q['prot_a']=='0' and q['prot_b']=='0': un.add(q['hI'])
    H=sorted(h for h in cl if wh=='all' or h in un);random.seed(5);random.shuffle(H);tot=len(H);H=H[part::np_]
    n=Counter();bad=[];T0=time.time();done=0
    for h in H:
        if time.time()-T0>lim: break
        L=[Dg(*w) for w in sorted(set(cl[h].values()))];n['types']+=len(L)
        while L:                       # split the bucket into true isomorphism classes
            A=L[0];G=[];rest=[]
            for B in L:
                g=[[B.ix[f[Z]] for Z in A.E] for f in isos(A.p,B.p)]
                (G.append((B,g)) if g else rest.append(B))
            aut=G[0][1];n['classes']+=1;n['large classes (star mode)']+=len(G)>STAR
            if len(G)>STAR: n['skipped pairs']+=len(G)*(len(G)-1)//2-(len(G)-1)
            for B,g in G[1:]:   # inverse direction for the star pairs
                if len(G)>STAR:
                    for gg in g:
                        inv=[0]*len(gg)
                        for k,v in enumerate(gg): inv[v]=k
                        check(B,G[0][0],inv,n,bad)
            for i in range(len(G)):
                Bi,gi=G[i];g0=gi[0];inv=[0]*len(g0)
                for k,v in enumerate(g0): inv[v]=k
                for j in range(i,len(G)):
                    if len(G)>STAR and i>0 and j>0 and j!=i: continue   # large classes: all (B0,Bj), (Bj,Bj); other pairs skipped
                    Bj,gj=G[j];n['pairs of types']+=1
                    for g in gj: check(Bi,Bj,[g[inv[k]] for k in range(len(g))],n,bad)   # all of Iso(Bi,Bj)
            L=rest
        done+=1
        if done%200==0: print(done,len(H),dict(n),'%.0fs'%(time.time()-T0),flush=True)
        if bad: print('BAD',min(bad,key=lambda b:b[0]),flush=True);break
    print('rank',rk,'part',part,'buckets',done,'of',len(H),'(total %d)'%tot,dict(n),'%.0fs'%(time.time()-T0))
    pickle.dump((n,bad,done,len(H)),open(f'out/bl{rk}_{wh}_{part}.pkl','wb'))
