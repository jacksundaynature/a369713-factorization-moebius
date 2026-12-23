# ANS-349 check: diagrams D -> P of Delta, C1..C5 from the definitions (graph_core.py), own code.
import sys
exec(open('graph_core.py').read())
def setpart(g):
    g=list(g)
    if not g: yield ();return
    h,r=g[0],g[1:]
    for k in range(len(r)+1):
        for idx in combinations(range(len(r)),k):
            B=(h,)+tuple(r[i] for i in idx)
            for q in setpart([r[i] for i in range(len(r)) if i not in idx]): yield (key(B),)+q
def refs(F):                       # all refinements of a partition F (tuple of sorted tuples)
    cur={()}
    for g in F:
        ps={tuple(sorted(p)) for p in setpart(g)};cur={tuple(sorted(a+b)) for a in cur for b in ps}
    return cur
rk=lambda F:sum(len(g)-1 for g in F)
grp=lambda F:tuple(g for g in F if len(g)>1)          # the formal family (members of size >= 2)
val=lambda F:key(sum(g) for g in F)
class Diag:
    def __init__(s,W,y):
        s.W,s.y=key(W),key(y);s.R=sorted({tuple(sorted(key(C) for C in r)) for r in reals(W,y)})
        D=set()
        for r in s.R: D|=refs(r)
        s.D=sorted(D,key=lambda F:(rk(F),F));s.di={F:i for i,F in enumerate(s.D)}
        s.dn=[{s.di[G] for G in refs(F)} for F in s.D]             # down-sets
        s.lc=[{j for j in s.dn[i] if rk(s.D[j])==rk(s.D[i])-1} for i in range(len(s.D))]
        s.I=Ivl(W,y);s.q=[s.I.ix[val(F)] for F in s.D]
        assert set(s.q)==set(range(len(s.I.E)))
        s.Puc=s.I.G;s.Plc=[set() for _ in s.I.E]
        for a,S in enumerate(s.Puc):
            for b in S: s.Plc[b].add(a)
        s.Prk=[s.I.rk[Z] for Z in s.I.E]
    def pdown(s,i):
        st=[i];seen={i}
        while st:
            u=st.pop()
            for v in s.Plc[u]:
                if v not in seen: seen.add(v);st.append(v)
        return seen
    def ptype(s,z):                # (atoms, sorted lower-cover counts of the coatoms) of [0,z]
        dn=s.pdown(z);at=sum(1 for v in dn if s.Prk[v]==1);return (at,tuple(sorted(len(s.Plc[v]) for v in s.Plc[z])))
    def autP(s):
        return isos(s.Puc,s.Puc,s.Prk,s.Prk)
    def autQ(s):                   # automorphisms of the diagram: graph on D u P, D covers, P covers, D->P edges
        n=len(s.D);G=[set(j for j in range(n) if i in s.lc[j]) | {n+s.q[i]} for i in range(n)]+[set(n+b for b in S) for S in s.Puc]
        col=[('D',rk(F)) for F in s.D]+[('P',r) for r in s.Prk];m={c:k for k,c in enumerate(sorted(set(col)))};col=[m[c] for c in col]
        return [p for p in isos(G,G,col,col)]
    def lift(s,al,f):              # principal lift of family f for the automorphism al of P: exists f' and iso dn(f)->dn(f') with q.gamma = al.q
        A=sorted(s.dn[f]);tgt=al[s.q[f]]
        for g in range(len(s.D)):
            if s.q[g]!=tgt or len(s.dn[g])!=len(A): continue
            B=sorted(s.dn[g])
            if sorted(al[s.q[i]] for i in A)!=sorted(s.q[i] for i in B): continue
            ia={v:k for k,v in enumerate(A)};ib={v:k for k,v in enumerate(B)}
            GA=[set(ia[j] for j in A if i in s.lc[j]) for i in A];GB=[set(ib[j] for j in B if i in s.lc[j]) for i in B]
            if isos(GA,GB,[al[s.q[i]] for i in A],[s.q[i] for i in B],first=True): return True
        return False
NAME={(1,(1,1)):'aaaa(=V)',(2,(1,2,2)):'aaab',(3,(1,2,2,2)):'aabb',(4,(2,2,2,2,3)):'aabc',(6,(2,2,2,3,3,3,3)):'abcd',(2,(1,2)):'H',(3,(2,2,2)):'F',
      (3,(1,2,2,3)):'L',(4,(2,2,2,3)):'J',(1,(1,)):'aa;aa;aa',(6,(2,2,2,2,2,3,3)):'T_A',(5,(2,2,2,2,2,3)):'T_BC',(4,(1,2,2,2,3)):'Delta',(4,(2,2,2,2,2)):'E',(6,(2,2,2,2,2,2)):'2x3pairs'}
def report(W,y,c,x,e,name=''):
    d=Diag(W,y);P=d.I;out=['== %s W=%s y=%s (c,x,e)=(%d,%d,%d)'%(name,list(key(W)),list(key(y)),c,x,e)]
    out.append(' realizations %d: %s'%(len(d.R),'; '.join(' '.join(''.join(map(str,g)) if False else ','.join(map(str,g)) for g in grp(r)) for r in d.R)))
    out.append(' |D| %d |P| %d ranks P %s ranks D %s'%(len(d.D),len(P.E),P.sz,[sum(1 for F in d.D if rk(F)==k) for k in range(rk(d.R[0])+1)]))
    fib=Counter(d.q);out.append(' nontrivial fibres: %s'%sorted(('top' if P.E[v]==key(y) else 'rk%d'%d.Prk[v],k) for v,k in fib.items() if k>1))
    top=P.ix[key(y)];r4=d.Prk[top]
    cos=[v for v in range(len(P.E)) if d.Prk[v]==r4-1] if r4==4 else []
    if cos: out.append(' coatom types: %s'%dict(Counter(NAME.get(d.ptype(v),str(d.ptype(v))) for v in cos)))
    # the Delta element t and its mark
    t=P.ix[key([3*c,2*c]+list((Counter(W)-Counter([c,c,c,x,e])).elements()))]
    rest=list((Counter(W)-Counter([c,c,c,x,e])).elements())
    atom=lambda u,v:P.ix[key([u+v]+list((Counter(W)-Counter([u,v])).elements()))]
    mk=atom(x,e);ats={'k':atom(c,c),'m':mk,'b':atom(c,x),'a':atom(c,e)}
    Apart=tuple(sorted([(c,c,c),key((x,e))]+[(v,) for v in rest]));ai=d.di[Apart];Aset={f for f in range(len(d.D)) if ai in d.dn[f]}
    aut=d.autP();mov=[al for al in aut if al[t]==t and al[mk]!=mk];assert all(al[t]==t for al in aut)
    adm=[f for f in range(len(d.D)) if f not in Aset]
    AQ=d.autQ();n=len(d.D);img={tuple(p[n+i]-n for i in range(len(P.E))) for p in AQ}
    # lifts
    nl=0;bad=0
    for al in aut:
        L=[f for f in range(len(d.D)) if d.lift(al,f)];nl+=len(L)
        exp=set(range(len(d.D))) if al[mk]==mk else set(adm)
        bad+=set(L)!=exp
    out.append(' |Aut P| %d, moving the mark %d, families containing A %d (admissible %d), |Aut Q| %d (image in Aut P %d, all fix the mark %s), principal lifts %d, lift<=>admissible violations %d'%(
        len(aut),len(mov),len(Aset),len(adm),len(AQ),len(img),all(al[mk]==mk for al in map(list,img)),nl,bad))
    out.append(' atom permutations: %s'%sorted({tuple(sorted((k,[n2 for n2,v in ats.items() if v==al[w]][0] if al[w] in ats.values() else 'other') for k,w in ats.items())) for al in aut}))
    return '\n'.join(out),d
if __name__=='__main__':
    M=[('Delta',[1,3,3,3,5],[6,9],3,1,5),('C1',[1,1,1,3,3,3,5],[2,6,9],3,1,5),('C2',[1,2,5,5,5,8,12],[10,13,15],5,2,8),('C3',[1,1,3,3,3,5,7],[6,8,9],3,1,5),
       ('C4',[1,1,3,3,3,3,5],[4,6,9],3,1,5),('C5',[1,3,3,3,3,3,5],[6,6,9],3,1,5)]
    for nm,W,y,c,x,e in M: print(report(W,y,c,x,e,nm)[0],flush=True)
