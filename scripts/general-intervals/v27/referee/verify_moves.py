"""Independent move checks; all data structures come from refcheck.py."""
from refcheck import *

def expansion(g):
    c=Counter(g)
    if len(c)==1:
        u=g[0]
        if len(g)==3:return ((u,u),(u,u))
        if len(g)==4:return ((u,u),(u,u,u))
    if sorted(c.values()) in ([1,2],[1,3]):
        u=next(x for x,n in c.items() if n>1);v=next(x for x,n in c.items() if n==1)
        return canon(((u,u),canon((u,)*(c[u]-1)+(v,))))
    return None

def admissible(p,X):
    for g in X:
        e=expansion(g)
        if e is None:return False
        u=next(x for x,n in Counter(g).items() if n>=2)
        if e in p.d:return False
        for r in p.rs:
            if g in r:
                rest=list(r);rest.remove(g)
                if any(Counter(t)[u]>1 or (len(g)==3 and len(set(g))==2 and overlap(t,g)) for t in rest):return False
            for t in r:
                if inside(g,t) and not(t in X and (t==g or (g==(u,)*3 and Counter(t)[u]==3 and len(t)==4))):return False
        if len(g)==4 and len(set(g))==2 and (u,)*3 not in X:return False
    return True

def rewrite(f,X):return canon(h for g in f for h in (expansion(g) if g in X else (g,)))

def check_N(a,b,m):
    inv={v:k for k,v in m.items()}
    x=frozenset(g for g in a.groups if len(m[(g,)])!=1)
    y=frozenset(g for g in b.groups if len(inv[(g,)])!=1)
    if not admissible(a,x) or not admissible(b,y):return False,None
    psi={g:m[(g,)][0] for g in a.groups-x}
    if set(psi.values())!=b.groups-y:return False,None
    for f in a.d:
        if canon(psi[g] for g in rewrite(f,x))!=rewrite(m[f],y):return False,None
    return True,(x,y,psi)

def unit(p,U):
    for r in p.rs:
        if inside(U,r):
            if any(overlap(c,e) for c in sub(r,U) for e in U):return False
        elif any(overlap(c,e) for c in r for e in U):return False
    for fs in p.fib.values():
        fs=[f for f in fs if f not in p.rs]
        rr=[restriction(f,U) for f in fs]
        if any(x!=y and not(x in ((),U) and y in ((),U)) for x,y in combinations(rr,2)):return False
    return True

def restriction(f,U):return tuple(g for g in f if any(inside(g,c) for c in U))
def allunits(p):return sorted({U for r in p.rs for U in subsets(r) if U and unit(p,U)})

def check_B(a,b,m):
    us=allunits(a);vs=set(allunits(b));pairs=[(u,m[u]) for u in us if m[u] in vs]
    inv={v:k for k,v in m.items()};badA={g for g in a.groups if len(m[(g,)])!=1};badB={g for g in b.groups if len(inv[(g,)])!=1}
    def covered(g,us):return any(inside(g,c) for u in us for c in u)
    # Enumerate all compatible systems; return the first full formula certificate.
    def rec(i,aa,bb):
        if all(covered(g,aa) for g in badA) and all(covered(g,bb) for g in badB):
            psi={g:m[(g,)][0] for g in a.groups if not covered(g,aa)}
            if set(psi.values())=={g for g in b.groups if not covered(g,bb)}:
                ok=True
                for f in a.d:
                    img=canon(tuple(psi[g] for g in f if not covered(g,aa))+tuple(g for u in aa for g in m[restriction(f,u)]))
                    if img!=m[f]:ok=False;break
                if ok:return aa,bb,psi
        for j in range(i,len(pairs)):
            u,v=pairs[j]
            if any(overlap(c,e) for c in u for z in aa for e in z):continue
            if any(overlap(c,e) for c in v for z in bb for e in z):continue
            z=rec(j+1,aa+[u],bb+[v])
            if z is not None:return z
        return None
    return rec(0,[],[])

# Explicit unique equivariant twelve-element map, independently checked below.
U=31;V=18
G=canon([U]*4+[V]);H=canon(((U,U),canon([U]*3+[V])))
def local_map(f):
    f=canon(f)
    switches={
        ((U,)*3,):canon(((U,U),(U,U))),
        canon(((U,U),(U,U))):((U,)*3,),
        canon(((U,)*3,canon((U,V)))):canon(((U,U),(U,U),canon((U,V)))),
        canon(((U,U),canon((U,U,V)))):(canon((U,U,U,V)),),
        (canon((U,U,U,V)),):canon(((U,U),canon((U,U,V)))),
        ((U,)*4,):canon(((U,U),(U,)*3)),
        (G,):H,
    }
    return switches.get(f,f)
def check_local():
    src=branch((G,));tgt=branch(H);m={f:local_map(f) for f in src}
    assert len(src)==len(tgt)==12 and set(m.values())==tgt
    assert all(packs(f,g)==packs(m[f],m[g]) for f in src for g in src)
    uv=canon((U,V))
    assert all((uv in f)==(uv in m[f]) for f in src)
    assert all(m[canon(f+(uv,))]==canon(m[f]+(uv,)) for f in src if canon(f+(uv,)) in src)
    return m

def check_exception(a,b,m):
    # a has G, b has H; keep the other kernel groups fixed.
    uv=canon((U,V));is_type=lambda g:inside(g,G) and Counter(g)[U]>=2
    assert all(G in r and all(Counter(c)[U]<=1 for c in sub(r,(G,))) for r in a.rs)
    assert all(inside(H,r) and all(Counter(c)[U]<=1 for c in sub(r,H)) for r in b.rs)
    for p,typed in ((a,is_type),(b,lambda g:any(inside(g,h) for h in H) and Counter(g)[U]>=2)):
        assert {sum(g) for g in p.groups if typed(g)}.isdisjoint({sum(g) for g in p.groups if not typed(g)})
    for f in a.d:
        fg=tuple(g for g in f if is_type(g));rest=tuple(g for g in f if not is_type(g))
        assert canon(local_map(fg)+rest)==m[f]
    return True

if __name__=='__main__':
    small=pickle.load(open('small.pkl','rb'));a,b,mm,c,d,ms=small
    print('local comparisons',len(check_local())**2)
    print('exception R+',check_exception(a,b,mm[0]),'N',check_N(a,b,mm[0])[0],'B',check_B(a,b,mm[0]))
    certs=[check_N(c,d,m) for m in ms]
    print('core N certificates',sum(z[0] for z in certs),'of',len(ms))
    assert all(z[0] for z in certs)
    g=(17,17,53)
    print('core group forced nonsimple in all maps',all(len(m[(g,)])>1 for m in ms),'unit can contain it',any(any(inside(g,C) for C in u) for u in allunits(c)))
    pickle.dump(certs,open('core_certificates.pkl','wb'))
