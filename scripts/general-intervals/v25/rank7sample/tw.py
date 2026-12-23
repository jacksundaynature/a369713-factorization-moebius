# Observation T and T' (claude/PARENT/TWIST.md), recomputed from the definitions with MARKS/graph/core.py.
# Not using twist.py.  For a pair (W,y): all elements of type Delta, protection (order definition), for each unprotected t:
#   orbit of the mark under Aut(P)_t;  the twists tau_sigma, sigma in Aut([0,t]);  T: {sigma(m): tau_sigma automorphism} = orbit;
#   T': every tau_sigma that is an automorphism with sigma(m) != m fixes every other Delta element s and its mark.
import sys,ast
exec(open('core.py').read())
cat,cls=ast.literal_eval(open('cat34.txt').read())
def ginv(sz,G,rk):
    dn=[0]*len(G)
    for S in G:
        for b in S: dn[b]+=1
    return (tuple(sz),tuple(sorted((rk[i],len(G[i]),dn[i]) for i in range(len(G)))))
REP={}
for k in cls:
    c=cat[k[0]];I=Ivl(c['W'],c['y']);REP.setdefault(ginv(I.sz,I.G,[I.rk[Z] for Z in I.E]),[]).append((k,I))
def rep_of(W,y):
    return REP[tuple(sorted(W)),tuple(sorted(y))] if False else None
CW={'D':([1,3,3,3,5],[6,9]),'C1':([1,1,1,3,3,3,5],[2,6,9]),'C2':([1,2,5,5,5,8,12],[10,13,15]),'C3':([1,1,3,3,3,5,7],[6,8,9]),'C4':([1,1,3,3,3,3,5],[4,6,9]),'C5':([1,3,3,3,3,3,5],[6,6,9])}
def classid(I):
    iv=ginv(I.sz,I.G,[I.rk[Z] for Z in I.E]);h=[k[0] for k,J in REP.get(iv,[]) if isos([set(s) for s in I.G],[set(s) for s in J.G],[0]*len(I.E),[0]*len(J.E),first=True)]
    assert len(h)==1;return h[0]
CID={n:classid(Ivl(*v)) for n,v in CW.items()};CSET={CID[n] for n in ('C1','C2','C3','C4','C5')}
SUBC={}
def subclass(S):
    if S not in SUBC: SUBC[S]=classid(Ivl(*S))
    return SUBC[S]
def ms_sub(a,b):
    a=list(a)
    for v in b: a.remove(v)
    return a
def analyse(W,y,only=None):
    P=Ivl(W,y);E=P.E;n=len(E);ix=P.ix;rk=[P.rk[Z] for Z in E]
    dn=[set() for _ in E]
    for a,S in enumerate(P.G):
        for b in S: dn[b].add(a)
    M=set()
    for r in reals(W,y):
        for C in r:
            for k in range(2,len(C)+1):
                for g in combinations(C,k): M.add(key(g))
    # Delta elements and marks
    deltas={}
    for i,Z in enumerate(E):
        if rk[i]!=3: continue
        S=P.sub(Z)
        if len(S[0])!=5 or subclass(S)!=CID['D']: continue
        c=min(S[1])//2;assert sorted(S[1])==[2*c,3*c],S
        xe=ms_sub(S[0],[c,c,c]);x,e=sorted(xe);assert x+e==2*c and x!=c
        mk=ix[key(ms_sub(W,[x,e])+[x+e])]
        prot_a=key((c,c,x,e)) in M
        prot_b=any(subclass(P.sub(E[z])) not in CSET for z in P.G[i])
        deltas[i]=dict(c=c,x=x,e=e,m=mk,prot=prot_a or prot_b,pa=prot_a,pb=prot_b)
    out=[]
    for t,d in deltas.items():
        if d['prot'] or (only and (d['c'],d['x'],d['e'])!=only): continue
        c,x,e,m=d['c'],d['x'],d['e'],d['m']
        outer={'xe':m,'cx':ix[key(ms_sub(W,[c,x])+[c+x])],'ce':ix[key(ms_sub(W,[c,e])+[c+e])]}
        # orbit of m under Aut(P)_t
        G=[set(s) for s in P.G];orb=set()
        for nm,b in outer.items():
            ca=[0]*n;cb=[0]*n;ca[t]=cb[t]=1;ca[m]=2;cb[b]=2
            if b==m or isos(G,G,ca,cb,first=True): orb.add(nm)
        # Aut(Delta) on [0,t]
        low=sorted(dn_closure(dn,t));li={v:k for k,v in enumerate(low)}
        LG=[set(li[w] for w in P.G[v] if w in li) for v in low]
        auts=isos(LG,LG,[rk[v] for v in low],[rk[v] for v in low])
        W0=ms_sub(W,[c,c,c,x,e]);y0=ms_sub(y,[2*c,3*c])
        P0=[Z for L in interval(W0,y0)[0] for Z in L] if y0 else [()]
        core={v:ms_sub(E[v],W0) for v in low}
        Emap={(v,z):ix[key(core[v]+list(z))] for v in low for z in P0}
        res={}
        for p in auts:
            sg={low[k]:low[p[k]] for k in range(len(low))}
            tau={};okw=True
            for (v,z),u in Emap.items():
                w=Emap[(sg[v],z)]
                if tau.get(u,w)!=w: okw=False;break
                tau[u]=w
            aut=False
            if okw:
                f=[tau.get(i,i) for i in range(n)]
                if len(set(f))==n and all({f[j] for j in P.G[i]}==P.G[f[i]] for i in range(n)): aut=True
            b=[k for k,v in outer.items() if v==sg[m]];assert len(b)==1;b=b[0]
            tp=None
            if aut and b!='xe':
                tp=all(f[s]==s and f[ds['m']]==ds['m'] for s,ds in deltas.items() if s!=t)
            res.setdefault(b,[]).append((okw,aut,tp))
        T={b for b,v in res.items() if any(a for _,a,_ in v)}
        out.append(dict(t=(c,x,e),orb=orb,T=T,Tp=[z for v in res.values() for _,_,z in v if z is not None],
                        wd=sum(w for v in res.values() for w,_,_ in v),pa=d['pa'],pb=d['pb']))
    return dict(size=n,ndelta=len(deltas),nunprot=sum(not d['prot'] for d in deltas.values()),res=out)
def dn_closure(dn,i):
    st=[i];seen={i}
    while st:
        u=st.pop()
        for v in dn[u]:
            if v not in seen: seen.add(v);st.append(v)
    return seen
