"""(iii) the 9 small components: every iso from down(K) becomes good after an automorphism of down(K)."""
import time
from lib266 import *
from p44mono import mono
Ks=[['u5'],['u3','u2'],['u3','u3'],['u4','u2'],['u2v','u2'],['u2v','uv'],['u2v','uv2'],['u2v','u2c'],['u2v','u2v']]
for spec in Ks:
    t0=time.time()
    t=[mono(s) for s in spec]; d=2*len(atoms(t)); t=pad(t,d); P=Poset(t)
    auts=isos(P,P)
    LC={i:frozenset(P.down[i]) for i in range(P.n)}
    twins=set()
    for i in range(P.n):
        for j in range(P.n):
            if i<j and P.rank(i)>=2 and LC[i]==LC[j]: twins|={i,j}
    ps=partners2(t,d)
    nf=0; nfix=0; nout=0; badtypes=set()
    for c in ps:
        Q=Poset(c)
        for f in isos(P,Q):
            nf+=1
            bad={i for i in range(P.n) if P.simple(i)!=Q.simple(f[i])}
            if not bad<=twins: nout+=1
            if any(all(P.simple(i)==Q.simple(f[b[i]]) for i in range(P.n)) for b in auts): nfix+=1
            badtypes.add(tuple(sorted(showe(P.el[i]) for i in bad)))
    print('K=%s |down|=%d |Aut|=%d twins=%s partners=%s isos=%d fixable=%d bad-outside-twins=%d badsets=%s %.1fs'%(
        showe(t),P.n,len(auts),sorted(showe(P.el[i]) for i in twins),[showe(c) for c in ps],nf,nfix,nout,sorted(badtypes),time.time()-t0),flush=True)
