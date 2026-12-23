# for unprotected t: is alpha_sigma: E(d,z)->E(sigma d,z), identity off im E, a well-defined automorphism of P?
import sys,csv
from collections import Counter
sys.path.insert(0,'.')
from iv import interval
def autos(D,edges):
    D=sorted(D,key=lambda t:-len(t)); lo={d:{a for a,b in edges if b==d} for d in D}; out=[]
    def rec(i,m,used):
        if i==len(D): out.append(dict(m)); return
        d=D[i]
        for t in D:
            if t in used or len(t)!=len(d): continue
            if {m[a] for a in lo[d]}==lo[t]:
                m[d]=t; rec(i+1,m,used|{t}); del m[d]
    rec(0,{},frozenset()); return out
allr=list(csv.DictReader(open(sys.argv[1]),delimiter='\t')); byt={}
for r in allr: byt.setdefault(r['type'],[]).append(r)
M=Counter()
rows=[r for r in allr if r['prot_a']=='0' and r['prot_b']=='0']
step=int(sys.argv[2]) if len(sys.argv)>2 else 1
C=Counter(); ex={}; bad=0
for r in rows[::step]:
    W=[int(v) for v in r['W'].split(',')]; y=[int(v) for v in r['y'].split(',')]
    c,x,e=int(r['c']),int(r['x']),int(r['e'])
    E,cov=interval(W,y); S=set(E)
    if len(E)!=int(r['|I|']): bad+=1; continue
    cv={(E[i],E[j]) for i,j in cov}
    W0=list(W)
    for v in (c,c,c,x,e): W0.remove(v)
    y0=list(y); y0.remove(2*c); y0.remove(3*c)
    P0,_=interval(W0,y0) if W0 else ([()],set())
    D,dc=interval([c,c,c,x,e],[2*c,3*c]); g={(D[i],D[j]) for i,j in dc}
    at=lambda p:tuple(sorted([sum(p)]+[v for v in (lambda L:[L.remove(q) for q in p] and L)([c,c,c,x,e])]))
    A={at(p):tuple(sorted(p)) for p in ((x,e),(c,x),(c,e))}
    auts=autos(D,g); assert len(auts)==6
    orb={tuple(sorted((x,e)))}|(set() if r['orbit_atoms']=='-' else {tuple(sorted(map(int,p.split(',')))) for p in r['orbit_atoms'].split(';')})
    good={}
    for s in auts:
        al={}; ok=True
        for d in D:
            for z in P0:
                a=tuple(sorted(d+z)); b=tuple(sorted(s[d]+z)); assert a in S and b in S
                if al.setdefault(a,b)!=b: ok=False
        if ok:
            f=lambda u:al.get(u,u)
            ok=len({f(u) for u in S})==len(S) and all((f(u),f(v)) in cv for u,v in cv)
        n=A[s[at((x,e))]]
        good[n]=good.get(n,False) or ok
        if ok and n!=tuple(sorted((x,e))):
            def el(rem,add):
                L=list(W)
                for q in rem: L.remove(q)
                return tuple(sorted(L+add))
            for q in byt[r['type']]:
                if q['delta_no']==r['delta_no']: continue
                assert q['W']==r['W']
                c1,x1,e1=int(q['c']),int(q['x']),int(q['e']); t1=el((c1,c1,c1,x1,e1),[2*c1,3*c1]); m1=el((x1,e1),[x1+e1])
                M[('prot' if q['prot_a']=='1' or q['prot_b']=='1' else 'unprot','fix' if f(t1)==t1 else 'MOVE','markfix' if f(m1)==m1 else 'MARKMOVE')]+=1
                if f(t1)!=t1 or f(m1)!=m1: ex.setdefault('other',[]).append((len(E),W,y,c,x,e,n,(c1,x1,e1)))
    for n,o in good.items():
        C[('inorbit' if n in orb else 'out','twist' if o else 'no')]+=1
        if (n in orb)!=o: ex.setdefault((n in orb,o),[]).append((len(E),W,y,c,x,e,n))
print('other marks',dict(M)); print(len(rows[::step]),'sizebad',bad,dict(C))
for k in ex: print(k,len(ex[k]),sorted(ex[k])[:4])
