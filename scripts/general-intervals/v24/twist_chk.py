"""Own check of Observation T, T' (in the strong form: every other Delta element has its whole lower interval fixed) from the
definition of the interval; the orbit of the mark is computed here by enumerating automorphisms, not read from a catalogue."""
import sys,pickle,itertools,time
from collections import Counter
sys.argv=[sys.argv[0]]+sys.argv[1:];args=sys.argv[1:]
src=open('ref325.py').read().split("if __name__")[0]
exec(src)
def add(Z,rem,new): L=Counter(Z);L.subtract(rem);assert min(L.values())>=0;return T(list(L.elements())+list(new))
def core(c,x,e):
    b=[c,c,c,x,e];g={'0':[], 'k':[(c,c)],'m':[(x,e)],'a':[(c,x)],'b':[(c,e)],'h':[(c,c,c)],'v':[(c,x,e)],'km':[(c,c),(x,e)],'ka':[(c,c),(c,x)],'kb':[(c,c),(c,e)],'t':[(c,c,c),(x,e)]}
    out={}
    for d,gs in g.items():
        r=Counter(b)
        for q in gs: r.subtract(q)
        out[d]=T(list(r.elements())+[sum(q) for q in gs])
    return out
def orbit(p,t,m,outs):
    # automorphisms fixing t, sending m to each outer atom: exact backtracking over levels by colour refinement
    N=list(p.rk);res={m}
    def refine(c1,c2):
        while True:
            f=lambda col:{Z:(col[Z],T(col[V] for V in p.lc[Z]),T(col[V] for V in p.uc[Z])) for Z in N}
            a,b=f(c1),f(c2);ks={k:i for i,k in enumerate(sorted(set(a.values())|set(b.values())))}
            n1={Z:ks[a[Z]] for Z in N};n2={Z:ks[b[Z]] for Z in N}
            if Counter(n1.values())!=Counter(n2.values()): return None
            if len(set(n1.values()))==len(set(c1.values())): return n1,n2
            c1,c2=n1,n2
    def search(c1,c2):
        r=refine(c1,c2)
        if r is None: return False
        c1,c2=r;cnt=Counter(c1.values());k=[x for x in cnt if cnt[x]>1]
        if not k:
            inv={c2[Z]:Z for Z in N};f={Z:inv[c1[Z]] for Z in N}
            return all(frozenset(f[V] for V in p.lc[Z])==p.lc[f[Z]] for Z in N)
        kk=min(k,key=lambda x:cnt[x]);Z=next(z for z in N if c1[z]==kk);M=max(c1.values())+1
        for Y in N:
            if c2[Y]==kk:
                a,b=dict(c1),dict(c2);a[Z]=M;b[Y]=M
                if search(a,b): return True
        return False
    base={Z:p.rk[Z] for Z in N}
    for o in outs:
        if o==m: continue
        a,b=dict(base),dict(base);a[t]=100;b[t]=100;a[m]=101;b[o]=101
        if search(a,b): res.add(o)
    return res
def run(W,y,tri,p=None):
    c,x,e=tri;p=p or P(W,y);W0=T((Counter(W)-Counter((c,c,c,x,e))).elements());y0=T((Counter(y)-Counter((2*c,3*c))).elements())
    p0=P(W0,y0) if W0!=y0 else None;zs=list(p0.rk) if p0 else [W0];K=core(c,x,e)
    E={(d,z):T(K[d]+z) for d in K for z in zs};assert all(v in p.rk for v in E.values())
    t=E['t',W0];nm={'m':E['m',W0],'a':E['a',W0],'b':E['b',W0]};good={}
    for pm in itertools.permutations('mab'):
        s=dict(zip('mab',pm));sg=lambda d:{'k'+q:'k'+s[q] for q in 'mab'}.get(d,s.get(d,d))
        f={};ok=True
        for (d,z),v in E.items():
            w=E[sg(d),z]
            if f.setdefault(v,w)!=w: ok=False;break
        if not ok: continue
        F={Z:f.get(Z,Z) for Z in p.rk}
        if len(set(F.values()))==len(F) and all(frozenset(F[V] for V in p.lc[Z])==p.lc[F[Z]] for Z in p.rk): good[pm]=F
    tw={nm[pm[0]] for pm in good};orb=orbit(p,t,nm['m'],nm.values())
    bad=sum(1 for pm,F in good.items() if pm[0]!='m' for s in p.delta if s!=t and any(F[Z]!=Z for Z in p.dn[s]))
    pairs=sum(1 for pm in good if pm[0]!='m')*(len(p.delta)-1)
    names=lambda S:sorted(k for k,v in nm.items() if v in S)
    return p.n,len(set(E.values())),len(p0.rk) if p0 else 1,names(tw),names(orb),bad,pairs,len(p.delta)
if args[0]=='ex':
    for W,y,t in [((4,5,6,6,6,6,7,7,8),(11,12,14,18),(6,5,7)),((4,5,6,6,6,6,7,7,8),(11,12,14,18),(6,4,8)),((3,3,4,5,5,5,6,7,7),(9,10,11,15),(5,3,7)),((3,3,3,3,4,4,4,5),(8,9,12),(4,3,5)),((1,2,3,3,3,4,4,4),(6,9,9),(3,2,4)),((4,5,5,6,6,6,6,8),(12,16,18),(6,4,8))]:
        print(W,y,t,'|P|,|im E|,|P0|, twist targets, orbit, T\' failures, T\' pairs, #Delta:',*run(W,y,t),flush=True)
else:
    t0=time.time();n=Counter();rows=pickle.load(open('out/side5.pkl','rb'))
    for r in rows:
        a=run(r['W'],r['y'],r['t']);n['t']+=1;n['T agree' if a[3]==a[4] else 'T FAIL']+=1;n["T' fail"]+=a[5];n["T' pairs"]+=a[6];n['size ok' if a[0]==r['size'] else 'size BAD']+=1;n['orb size ok' if len(a[4])==r['orb'] else 'orb BAD']+=1;n['yes']+=len(a[4]);n['no']+=3-len(a[4])
    print(dict(n),round(time.time()-t0,1),'s')
