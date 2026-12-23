"""Observations T, T', S for all unprotected t of rank five or six, from the definition of the interval. Orbits are computed here
(complete search for automorphisms), not read. usage: obsS.py rank part nparts"""
import sys,pickle,itertools,time
from collections import Counter
rk,part,np_=map(int,sys.argv[1:4]);sys.argv=['x','ex']
exec(open('twist_chk.py').read().split("def run(")[0])
exec(open('ex339.py').read().split("def check")[0].split('import sys',1)[1].split('\n',1)[1])
s=open('ex_v24.py').read();exec("def fam(R):"+s.split("def fam(R):")[1].split("def deltas")[0])
n=Counter();ex=[];t0=time.time()
for r in pickle.load(open(f'out/side{rk}.pkl','rb'))[part::np_]:
    W,y,(c,x,e)=r['W'],r['y'],r['t'];p=P(W,y);W0=T((Counter(W)-Counter((c,c,c,x,e))).elements());y0=T((Counter(y)-Counter((2*c,3*c))).elements())
    zs=list(P(W0,y0).rk);K=core(c,x,e);E={(d,z):T(K[d]+z) for d in K for z in zs};assert all(v in p.rk for v in E.values())
    fib={}
    for (d,z),v in E.items(): fib.setdefault(v,set()).add(d)
    t=E['t',W0];nm={q:E[q,W0] for q in 'mab'};orb=orbit(p,t,nm['m'],nm.values());assert len(orb)==r['orb'] and p.n==r['size']
    R=realiz(W,y);side=[g for g in R if not has(g,(c,c,c),(x,e)) and not has(g,(c,c),(c,x,e))];assert len(side)==len(r['side'])
    I=set()
    for g in side:
        C=Counter(W)
        for k in g: C.subtract(k)
        I|=fam(g)
    good={}
    for pm in itertools.permutations('mab'):
        sg=dict(zip('mab',pm));f={};ok=True
        for (d,z),v in E.items():
            w=E[(d[:-1]+sg[d[-1]]) if d[-1] in 'mab' else d,z]
            if f.setdefault(v,w)!=w: ok=False;break
        if ok:
            F={Z:f.get(Z,Z) for Z in p.rk}
            if all(frozenset(F[V] for V in p.lc[Z])==p.lc[F[Z]] for Z in p.rk): good[pm]=F
    for b in 'mab':
        i=nm[b] in orb;tw=any(pm[0]==b for pm in good);n['T',i,tw]+=1
        if b!='m':
            lab={'m':1,'km':1,b:2,'k'+b:2};M=all(len({lab.get(d,0) for d in ds})==1 for ds in fib.values())
            U={v for v,ds in fib.items() if ds&set(lab)};nine=not(U&I);n['S',i,M,nine]+=1
            tr=dict(m=b,a='a',b='b');tr[b]='m';trans=tuple(tr[q] for q in 'mab') in good;n['transp twist',trans,'M&9',M and nine]+=1
            if i!=(M and nine) or i!=tw: ex.append((W,y,(c,x,e),b))
    for pm,F in good.items():
        if pm[0]!='m':
            for s_ in p.delta:
                if s_!=t: n["T' ok",all(F[Z]==Z for Z in p.dn[s_])]+=1
    n['t']+=1
    if n['t']%1000==0: print(n['t'],round(time.time()-t0),'s','exceptions',len(ex),flush=True)
print('rank',rk,part,np_,sorted(n.items(),key=str),'EXC',len(ex),ex[:5],round(time.time()-t0),'s')
