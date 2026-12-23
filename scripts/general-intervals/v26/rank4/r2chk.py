# ANS-350 Sec.2 check (R2). Presentations around a Delta coatom outside C1..C5 (c<=cmax, 1<=x<c, e=2c-x):
#  pair  : W=c^3xe+pq, y={2c,3c,2c}, p+q=2c, pq!=cc, p<=q<=N   (xe or two distinct new values)
#  att2c : W=c^3xe+h, y={2c+h,3c};  att3c : W=c^3xe+h, y={2c,3c+h};  h<=N ;  five: W=c^3xe, y={5c}
# For each: realizations, coatom type multiset, atoms; actual marks of every Delta coatom (from D);
# the ANS-350 selector of each row vs the actual mark; all automorphisms of P preserve the marks;
# all isomorphisms from a bucket representative to every other presentation preserve the marks.
import sys,time,pickle
exec(open('r4.py').read().split("if __name__")[0])
DT=(4,(1,2,2,2,3))
def nm(d,v): return NAME.get(d.ptype(v),str(d.ptype(v)))
def atoms_below(d,z): return {v for v in d.pdown(z) if d.Prk[v]==1}
def marks(d):
    top=max(range(len(d.I.E)),key=lambda v:d.Prk[v]);r=d.Prk[top]
    out={}
    for t in range(len(d.I.E)):
        if d.Prk[t]!=3 or d.ptype(t)!=DT: continue
        ms=set()
        for f in range(len(d.D)):
            if d.q[f]!=t or rk(d.D[f])!=3: continue
            G=grp(d.D[f])
            if len(G)!=2: continue
            for A,B in (G,G[::-1]):
                if len(A)==3 and len(set(A))==1 and len(B)==2 and sum(B)==2*A[0] and B!=(A[0],A[0]):
                    rest=list((Counter(d.W)-Counter(B)).elements());fam=tuple(sorted([tuple(B)]+[(v,) for v in rest]))
                    ms.add(d.q[d.di[fam]])
        assert len(ms)==1,(d.W,d.y,t,ms);out[t]=ms.pop()
    return out
def struct(d,t):
    dn=d.pdown(t);at=atoms_below(d,t)
    r2=[z for z in dn if d.Prk[z]==2];u=[z for z in r2 if len(atoms_below(d,z))==1];g=[z for z in r2 if len(atoms_below(d,z))==3]
    assert len(u)==1 and len(g)==1;k=atoms_below(d,u[0]);assert len(k)==1;k=k.pop()
    return u[0],g[0],k,at-{k}
def selector(d,t,row):
    u,g,k,O=struct(d,t);top=[v for v in range(len(d.I.E)) if d.Prk[v]==4][0];cos=list(d.Plc[top])
    ty={v:nm(d,v) for v in cos}
    if row=='att2c_c':
        H=[v for v in cos if ty[v]=='H'];S=O-set().union(*[atoms_below(d,v) for v in H]);return S
    if row=='att2c_xe':
        E=[v for v in cos if ty[v]=='E'];A=[v for v in cos if ty[v]=='aaab'];assert len(E)==1 and len(A)==1
        mb=O&atoms_below(d,E[0]);assert len(mb)==2;b=mb&atoms_below(d,A[0]);assert len(b)==1;return mb-b
    if row=='att2c_new':
        T=[v for v in cos if ty[v]=='T_BC'];assert len(T)==1;return O&atoms_below(d,T[0])
    if row=='pair_xe':
        return {o for o in O if any(d.Prk[z]==2 and atoms_below(d,z)=={o} for z in range(len(d.I.E)))}
    if row=='pair_new':
        ts=[v for v in cos if ty[v]=='Delta'];assert len(ts)==2;s=[v for v in ts if v!=t][0];Os=struct(d,s)[3]
        def adj(o1,o2): return any(d.Prk[z]==2 and {o1,o2}<=atoms_below(d,z) for z in range(len(d.I.E)))
        deg={o:sum(adj(o,o2) for o2 in Os) for o in O};assert sorted(deg.values())==[1,1,3],deg
        return {o for o in O if deg[o]==3}
    if row in('att3c_new','att3c_x'):
        w0=[v for v in cos if u in d.Plc[v] and ty[v]=='aaab'];v0=[v for v in cos if g in d.Plc[v] and ty[v] in('aabc','abcd')]
        assert len(w0)==1 and len(v0)==1,(w0,v0);w0,v0=w0[0],v0[0]
        n=atoms_below(d,w0)-{k};assert len(n)==1;n=n.pop();dv=d.pdown(v0)
        if row=='att3c_new':
            assert ty[v0]=='abcd'
            return {o for o in O if any(d.Prk[z]==2 and {o,n}<=atoms_below(d,z) and len(atoms_below(d,z))==2 for z in dv)}
        assert ty[v0]=='aabc'
        two=[a for a in atoms_below(d,v0) if sum(1 for z in d.Plc[v0] if a in atoms_below(d,z))==2];assert len(two)==1
        return O-{two[0]}-{n}
def rowof(c,x,e,kind,h):
    if kind=='pair': return 'pair_xe' if h==key((x,e)) else 'pair_new'
    if kind=='five': return 'five'
    if kind=='att2c': return 'att2c_c' if h==c else 'att2c_xe' if h in(x,e) else 'att2c_new'
    return 'att3c_c' if h==c else 'att3c_x' if h in(x,e) else 'att3c_new'
part,np_,cmax,N=map(int,sys.argv[1:5]);T0=time.time();C=Counter();bad=[];k_=-1;keep=[]
for c in range(2,cmax+1):
    for x in range(1,c):
        e=2*c-x;k_+=1
        if k_%np_!=part: continue
        L=[]
        for p in range(1,c+1):
            q=2*c-p
            if (p,q)==(c,c) or q>N: continue
            if {p,q}&{c,x,e} and key((p,q))!=key((x,e)): continue
            L.append(('pair',key((p,q)),[c,c,c,x,e,p,q],[2*c,3*c,2*c]))
        for h in range(1,N+1):
            L.append(('att2c',h,[c,c,c,x,e,h],[2*c+h,3*c]));L.append(('att3c',h,[c,c,c,x,e,h],[2*c,3*c+h]))
        L.append(('five',None,[c,c,c,x,e],[5*c]))
        for kind,h,W,y in L:
            if not sumfree_reduced(W,y): continue
            d=Diag(W,y);row=rowof(c,x,e,kind,h);top=d.I.ix[key(y)];cos=d.Plc[top]
            at=sum(1 for v in range(len(d.I.E)) if d.Prk[v]==1)
            sig=(len(d.I.E),at,tuple(sorted(Counter(nm(d,v) for v in cos).items())))
            R=tuple(sorted(tuple(sorted(grp(r))) for r in d.R));nR=len(d.R)
            mk=marks(d)
            # selector
            selok=None
            if row not in('five','att3c_c'):
                selok=all(selector(d,t,row)=={mk[t]} for t in mk)
            aut=d.autP();autok=all(al[mk[t]]==mk[al[t]] for al in aut for t in mk)
            C[(row,sig,nR,selok,autok)]+=1
            if selok is False or not autok: bad.append((row,W,y,selok,autok))
            keep.append((row,sig,W,y))
for kk,v in sorted(C.items(),key=str): print(v,kk)
print('exceptions',len(bad),bad[:5],'%.0fs'%(time.time()-T0))
pickle.dump(keep,open('r2keep_%d.pkl'%part,'wb'))
