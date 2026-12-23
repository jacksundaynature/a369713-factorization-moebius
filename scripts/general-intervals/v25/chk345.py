"""ANS-345 on the complete lists (automorphisms) and on the 700-element example. usage: chk345.py rank part nparts | chk345.py ex"""
import sys,pickle,itertools,time
from collections import Counter,defaultdict
from mixswap import reals,pk,core,minus,T
def fams(Rs):
    out=set()
    for R in Rs:
        for ch in itertools.product(*[pk(g) for g in R if len(g)>1]): out.add(T(sum(ch,())))
    return out
def val(W,f): return T(list(minus(W,sum(f,())))+[sum(g) for g in f])
def coords(W,y,c,x,e):
    W0=minus(W,(c,c,c,x,e));K=core(c,x,e);R0=reals(W0,minus(y,(2*c,3*c)));P0={val(W0,f) for f in fams(R0)};E={}
    for d,k in K.items():
        g=list(minus((c,c,c,x,e),sum(k,())))+[sum(h) for h in k]
        for z in P0: E[d,z]=T(g+list(z))
    return W0,E
def sideR(W,y,c,x,e):
    return [R for R in reals(W,y) if not((c,c,c) in R and T((x,e)) in R) and not((c,c) in R and T((c,x,e)) in R)]
if sys.argv[1]=='ex':
    W=(40,)*3+(44,51)+(60,)*3+(69,76,980,1000,1005,1025);y=(120,180,1056,1060,1065,1069);c,x,e=60,44,76
    A=reals(W,y);S=sideR(W,y,c,x,e);F=fams(A);W0,E=coords(W,y,c,x,e);I={val(W,f) for f in fams(S)}
    print('realizations',len(A),'side',len(S),'families',len(F),'elements',len({val(W,f) for f in F}),'coordinates',len(E),'values',len(set(E.values())))
    print('side intersection',sorted((k[0],len(W0)-len(k[1])) for k,v in E.items() if v in I));sys.exit()
rk,p,q=map(int,sys.argv[1:4]);n=Counter();t0=time.time();rows=pickle.load(open(f'../v24/out/side{rk}.pkl','rb'));cen=Counter((r['W'],r['y'],r['t'][0]) for r in rows)
for r in rows[p::q]:
    W,y,(c,x,e)=r['W'],r['y'],r['t'];mv=r['orb']>1;S=sideR(W,y,c,x,e);xe=T((x,e))
    n['t','moved',mv]+=1
    n['4.1: another unprotected core with the same centre',cen[W,y,c]>1,'moved',mv]+=1
    n['4.3: ccc packs beside t',any(Counter(g)[c]>=3 for R in S for g in R),'moved',mv]+=1
    n['(K): member of sum 3c containing c beside t',any(sum(g)==3*c and c in g for R in S for g in R),'moved',mv]+=1
    if mv:
        orb={T(map(int,s.split(','))) for s in r['orba'].split(';') if s!='-'}|{xe}
        W0,E=coords(W,y,c,x,e);inv={v for (d,z),v in E.items() if d=='m'};F=fams(reals(W,y));I={val(W,f) for f in fams(S)}
        a=[xe in f for f in F if val(W,f) in inv];n['5.1: families over E(m,z) with literal xe']+=sum(a);n['5.1 EXCEPTIONS']+=len(a)-sum(a)
        lab={'m','km'}|{k+s for s,pr in(('n',T((c,x))),("n'",T((c,e)))) if pr in orb for k in('','k')}
        n['(N) EXCEPTIONS']+=sum(v in I for (d,z),v in E.items() if d in lab)
print('rank',rk,p,q,round(time.time()-t0),'s')
for k,v in sorted(n.items(),key=str): print('  ',k,v)
