import random,time
from ref325 import *
ne,N,rmax,lim=map(int,sys.argv[1:5]);random.seed(1);t0=time.time()
Cs=[P([1]*3+[3]*3+[5],[2,6,9]),P([1,2,5,5,5,8,12],[10,13,15]),P([1,1,3,3,3,5,7],[6,8,9]),P([1,1]+[3]*4+[5],[4,6,9]),P([1]+[3]*5+[5],[6,6,9])]
low=lambda p,z:(p.dn[z])
class Low:  # lower interval as a poset object usable by isos()
    def __init__(s,p,z):
        D=p.dn[z];s.lev=[[v for v in L if v in D] for L in p.lev];s.lev=[l for l in s.lev if l];s.rk={v:p.rk[v] for v in D};s.lc={v:p.lc[v] for v in D}
        s.uc={v:p.uc[v]&D for v in D};s.at={v:p.at[v] for v in D}
memo={}
def exc(p,z):
    X=Low(p,z);k=(tuple(len(l) for l in X.lev),T(len(X.lc[v]) for v in X.lc),T(len(X.uc[v]) for v in X.uc))
    if not any([len(l) for l in C.lev]==[len(l) for l in X.lev] for C in Cs): return False
    return any(next(isos(X,C,1),None) is not None for C in Cs)
Ws=set()
for c in range(1,N+1):
    for x in range(1,c):
        for ex in itertools.combinations_with_replacement(range(1,N+1),ne):
            if 2*c-x<=N: Ws.add(T((c,c,c,x,2*c-x)+ex))
def parts(W):
    out=set()
    def rec(rem,cur):
        if not rem: out.add(T(cur));return
        a,rest=rem[0],rem[1:]
        for r in range(1,len(rest)+1):
            if len(rest)-r==1: continue
            for ix in set(itertools.combinations(range(len(rest)),r)): rec(tuple(v for i,v in enumerate(rest) if i not in ix),cur+[a+sum(rest[i] for i in ix)])
    rec(W,[]);return out
R=Counter();cls=defaultdict(list);small=[]
WL=sorted(Ws);random.shuffle(WL);complete=True
for W in WL:
    if time.time()-t0>lim: complete=False;break
    R['W']+=1
    for y in parts(W):
        r=len(W)-len(y)
        if r>rmax or set(W)&set(y): continue
        M=groups(realiz(W,y))
        if any(sum(g) in W for g in M): continue
        p=P(W,y)
        if not p.delta: continue
        R['pairs']+=1;R[f'rank{r}']+=1
        L=Counter((p.rk[z],p.lc[z]) for z in p.rk if p.rk[z]>=2)
        if max(L.values())>2: R['VIOL lc>2']+=1
        A=list(isos(p,p,2000));R['aut']+=len(A)
        if len(A)==2000: R['capped']+=1
        sh={}
        for t in p.delta:
            c,x,e=p.normal(t);w=[s for s in p.xi if p.at[s]==p.at[t]];R['delta']+=1
            if bool(w)!=(T((c,c,x,e)) in M): R['VIOL xi iff']+=1
            m=p.mark[t]
            for s in w:
                if [a for a in p.at[s] if len([k for k in p.lc[s] if a in p.lc[k]])==2]!=[m]: R['VIOL xi atom']+=1
            four=[z for z in p.uc[t]];pr=any(not exc(p,z) for z in four);sh[t]=(bool(w),pr);R['shield xi']+=bool(w);R['shield r4']+=pr
            for g in A:
                if g[m]!=p.mark[g[t]]:
                    R['aut moves mark']+=1
                    if w: R['VIOL xi protect']+=1
                    if pr: R['VIOL r4 protect']+=1
            # 5.1
            o=p.outer(t);I=p.dn[t]
            for a,b in itertools.combinations(o,2):
                k=lambda q:next(k for k in p.lc[t] if q in p.lc[k] and len(p.lc[k])==2)
                U=lambda z:{w2 for w2 in p.rk if w2 not in I and z in p.dn[w2]}
                crit=U(a)==U(b) and U(k(a))==U(k(b));f={z:z for z in p.rk};f[a],f[b]=b,a;f[k(a)],f[k(b)]=k(b),k(a)
                isaut=all(frozenset(f[v] for v in p.lc[z])==p.lc[f[z]] for z in p.rk);R['5.1 tests']+=1;R['5.1 swaps']+=isaut
                if crit!=isaut: R['VIOL 5.1']+=1
            if r==4 and not w and not pr: pass
            if r==4 and not w and len({g[m] for g in A if g[t]==t})==1: small.append((p.n,W,y))
        key=(r,p.n,tuple(len(l) for l in p.lev),T((p.rk[z],len(p.lc[z]),len(p.uc[z]),T(len(p.lc[v]) for v in p.lc[z])) for z in p.rk))
        for reps in cls[key]:
            q,sq=reps;its=list(isos(q,p,500))
            if its:
                R['cross pairs']+=1;R['cross isos']+=len(its);okA=False
                for g in its:
                    mv=[t for t in q.delta if g[q.mark[t]]!=p.mark[g[t]]];okA|=not mv
                    for t in mv:
                        if sq[t][0]: R['VIOL cross xi']+=1
                        if sq[t][1]: R['VIOL cross r4']+=1
                if not okA: R['VIOL (A)' if len(its)<500 else 'A undecided']+=1;print('A?',q.W,q.y,p.W,p.y,flush=True)
                if len(reps)and random.random()<0.9: break
        else: cls[key].append((p,sh))
print(sys.argv[1:],'values W',len(WL),'complete',complete,dict(R),'classes(new reps)',sum(map(len,cls.values())),'smallest unshielded rigid rank4',sorted(small)[:3],round(time.time()-t0),flush=True)
