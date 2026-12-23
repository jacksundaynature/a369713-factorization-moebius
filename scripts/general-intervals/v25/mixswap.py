"""Every coincidence E(d,z)=E(d',w) with d in {m,km}, d' not in {m,km}: (i) only the types allowed by the proof occur; (ii) the exchanged
realization R* (all representatives G of w inside all realizations of (W0,y0), one representative F of z, xe matched as in the proof,
all matchings of the other members up to equal groups) is a realization beside t into which xe packs. Independent of the class P.
usage: mixswap.py rank part nparts | mixswap.py ex"""
import sys,pickle,itertools,time
from collections import Counter,defaultdict
T=lambda s:tuple(sorted(s))
def subs(g):
    out={()}
    for v in g: out|={T(s+(v,)) for s in out}
    return out
def minus(a,b): return T((Counter(a)-Counter(b)).elements())
def reals(W,y):                       # partitions of W into classes with sums y (all classes, singletons included)
    out=set()
    def go(W,y,acc):
        if not y: 
            if not W: out.add(T(acc))
            return
        s=y[-1]
        for g in subs(W):
            if g and sum(g)==s: go(minus(W,g),y[:-1],acc+[g])
    go(T(W),T(y),[]);return out
def packs(g):                         # families (multisets of groups of size>=2) packing into the class g
    out={()}
    for a in subs(g):
        if len(a)>=2:
            for f in packs(minus(g,a)): out.add(T(f+(a,)))
    return out
memo={}
def pk(g):
    if g not in memo: memo[g]=packs(g)
    return memo[g]
def core(c,x,e):
    a,b=T((c,x)),T((c,e));xe=T((x,e));cc=(c,c)
    return {'0':[], 'k':[cc],'m':[xe],'n':[a],"n'":[b],'h':[(c,c,c)],'v':[T((c,x,e))],'km':[cc,xe],'kn':[cc,a],"kn'":[cc,b],'t':[(c,c,c),xe]}
def run(W,y,c,x,e,n,cap=200):
    W0=minus(W,(c,c,c,x,e));y0=minus(y,(2*c,3*c));K=core(c,x,e);xe=T((x,e));cc=(c,c);cxe=T((c,x,e))
    R0s=reals(W0,y0);val=lambda f:T(list(minus(W0,sum(f,())))+[sum(g) for g in f]);rep=defaultdict(list)
    for R0 in R0s:
        for ch in itertools.product(*[pk(g) for g in R0]):
            rep[val(sum(ch,()))].append((R0,ch))
    side=[R for R in reals(W,y) if not ((c,c,c) in R and xe in R) and not (cc in R and cxe in R)] ; beside=any(Counter(g)[x] and Counter(g)[e] for R in side for g in R)
    fib=defaultdict(list)
    for d,k in K.items():
        for z in rep: fib[T(list(minus((c,c,c,x,e),sum(k,())))+[sum(g) for g in k]+list(z))].append((d,z))
    found=False
    for L in fib.values():
        for d,z in L:
            if d not in('m','km'): continue
            for d2,w in L:
                if d2 in('m','km'): continue
                found=True;ty=d+'-'+d2.replace("'","");n[ty]+=1
                assert ty in('m-k','m-n','m-h','m-kn','km-n','km-h','km-v','km-kn'),ty
                F=sum(rep[z][0][1],())
                if ty=='km-kn': dd,kk=['m'],K[d2[1:]]; dl=[xe]
                else: dl=K[d];kk=K[d2]
                src=list(kk)                                  # core members to be replaced, then the residual ones
                for R0,ch in rep[w][:cap]:
                    # slots: (class, list of members to replace); core classes
                    A=[((c,c,c),[]),(xe,[])];B=[(cc,[]),(cxe,[])]
                    if ty in('m-h','km-h'): cr=[((c,c,c),[(c,c,c)]),(xe,[])]
                    else:
                        cr=[(cc,[cc] if cc in kk else []),(cxe,[g for g in kk if g!=cc])]
                    sl=cr+[(g,list(f)) for g,f in zip(R0,ch)]
                    pos=[(i,g) for i,(_,f) in enumerate(sl) for g in f];new=list(dl)+list(F)
                    assert T(sum(g) for _,g in pos)==T(sum(g) for g in new)
                    by=defaultdict(list)
                    for g in new: by[sum(g)].append(g)
                    ps=defaultdict(list)
                    for i,g in pos: ps[sum(g)].append((i,g))
                    opts=[[list(zip(ps[s],q)) for q in set(itertools.permutations(by[s]))] for s in by]
                    for ch2 in itertools.product(*opts):
                        R=[list(minus(g,sum(f,()))) for g,f in sl]
                        for pr in ch2:
                            for (i,_),g in pr: R[i]+=list(g)
                        R=T(T(g) for g in R);assert T(sum(g) for g in R)==T(y) and T(sum(R,()))==T(W)
                        assert not((c,c,c) in R and xe in R) and not(cc in R and cxe in R) and any(Counter(g)[x] and Counter(g)[e] for g in R),(W,y,c,x,e,ty,R)
                        n['R* ok']+=1
    n['t']+=1;n['m-mixed',found,'xe packs beside t',beside]+=1
    return found
if __name__=='__main__':
    n=Counter();t0=time.time();ex=[]
    if sys.argv[1]=='ex':
        run((900,)*2+(1000,)*5+(1100,)*2+(2400,2500,7151,7251),(2000,3000,3400,3500,8151,8251),1000,900,1100,n)
    else:
        rk,p,q=map(int,sys.argv[1:4])
        for r in pickle.load(open(f'../v24/out/side{rk}.pkl','rb'))[p::q]:
            if run(r['W'],r['y'],*r['t'],n): ex.append((r['size'],r['W'],r['y'],r['t'],r['orb']))
        print('rank',rk,p,q,'orbits of the t with an m-mixed fibre',Counter(z[4] for z in ex),'smallest',sorted(ex)[:2])
    print(sorted(n.items(),key=str),round(time.time()-t0),'s')
