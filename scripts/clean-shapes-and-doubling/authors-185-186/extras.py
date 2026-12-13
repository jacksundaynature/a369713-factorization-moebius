from doubling import *
from sympy import zeros,ZZ
from sympy.matrices.normalforms import smith_normal_form

def coinv(mu):
    ws=words(mu); idx={w:i for i,w in enumerate(ws)}; A=zeros(len(ws))
    for j,w in enumerate(ws):
        A[j,j]=1
        for v,a in action(w,len(mu)).items():A[idx[v],j]-=a
    S=smith_normal_form(A,domain=ZZ)
    return [abs(int(S[i,i])) for i in range(len(ws)) if abs(S[i,i])>1]

def ambiguity(mu):
    P=Poset(bottom(mu+(1,1)));Q=Poset(bottom(mu+(2,)))
    tau=[P.idx[canon(b[:-2]+(b[-1],b[-2]) for b in p)] for p in P.p]
    qi=[Q.idx[canon(b[:-2]+(b[-1]+b[-2],) for b in p)] for p in P.p]
    by={}
    for i in bits(P.proper):
        for j in bits(P.up[i]&P.proper&~(1<<i)):
            c=(i,j);c=min(c,tuple(tau[v] for v in c));im=tuple(qi[v] for v in c)
            if im in by and by[im]!=c:return {'lift1':[P.p[v] for v in by[im]],'lift2':[P.p[v] for v in c],'image':[Q.p[v] for v in im]}
            by[im]=c
    return None
out=[]
for mu in [(1,),(2,),(3,),(4,),(5,),(6,),(1,1),(2,1),(2,2),(3,2),(4,2),(2,2,2)]:
    r={'mu':mu,'coinvariant_torsion':coinv(mu),'edge_ambiguity':ambiguity(mu)};out.append(r);print(json.dumps(r),flush=True)
open('extras.json','w').write(json.dumps(out))
