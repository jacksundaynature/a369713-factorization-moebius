import sys; sys.path.insert(0,'.')
from qd import *
from examples import P, ex  # reuses example builds (prints them again)
def all_isos(G1, G2):
    res=[]
    c1,c2=joint_refine(G1,list(G1.cols),G2,list(G2.cols))
    if c1 is None: return res
    def rec(c1,c2,d):
        C=Counter(c1)
        if all(v==1 for v in C.values()):
            pos={c:i for i,c in enumerate(c2)}; m=[pos[c] for c in c1]
            if all((m[a],m[b]) in G2.E for a,b in G1.E): res.append(m)
            return
        t=min((k for k,v in C.items() if v>1), key=lambda k:(C[k],k))
        v=next(i for i in range(G1.n) if c1[i]==t); nc=hash(('ind',d,t))
        for w in range(G2.n):
            if c2[w]!=t: continue
            e1=list(c1); e2=list(c2); e1[v]=nc; e2[w]=nc
            f1,f2=joint_refine(G1,e1,G2,e2)
            if f1 is not None: rec(f1,f2,d+1)
    rec(c1,c2,0); return res
print('-----')
def lemma11_check(p):
    # interval order from merging (reachability) vs order induced by D: Z<=Z' iff exist reps z<=z'
    n=len(p.I); up=[{i} for i in range(n)]
    ch=True
    adj={}
    for a,b in p.Icov: adj.setdefault(a,[]).append(b)
    order=sorted(range(n), key=lambda i: -len(p.W)+len(p.I[i]))
    for i in sorted(range(n), key=lambda i: len(p.I[i])):  # top first
        for b in adj.get(i,[]): up[i] |= up[b]
    ind=set()
    nD=len(p.D)
    for j in range(nD):
        b=p.Dbelow[j]
        for i in range(nD):
            if b>>i &1 or i==j: ind.add((p.pi[i],p.pi[j]))
    reach={(i,j) for i in range(n) for j in up[i]}
    return reach==ind
for k in P: print(k,'Lemma 1.1 order check', lemma11_check(P[k]))
p=P['P38']
I=p.interval_graph(); Q=p.diagram_graph(); nD=len(p.D)
AI=all_isos(I,I); AQ=all_isos(Q,Q)
img={tuple(m[nD+i]-nD for i in range(len(p.I))) for m in AQ}
print('|Aut I|',len(AI),'|Aut Q|',len(AQ),'image of Aut Q in Aut I:',len(img))
A=p.I.index((3,3,4,5)); B=p.I.index((3,3,3,6))
swapAB=[m for m in AI if m[A]==B and m[B]==A]
print('automorphisms of I exchanging A=<1,3> and B=<1,5>:',len(swapAB),'; lifted:',sum(1 for m in swapAB if tuple(m) in img))
print('Q autos of E vs I autos of E:', len(all_isos(P['E'].diagram_graph(),P['E'].diagram_graph())), len(all_isos(P['E'].interval_graph(),P['E'].interval_graph())))
