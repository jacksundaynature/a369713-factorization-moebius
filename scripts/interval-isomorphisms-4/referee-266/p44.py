"""(ii) Prop 4.4 (a)-(d): for each t, all partners and all isos; count isos sending {u^2v} to non-simple."""
import sys, time
from lib266 import *

U=(1,0,0,0); 
def mono(s):
    m=[0]*4
    i=0
    while i<len(s):
        c='uvcd'.index(s[i]); e=1
        if i+1<len(s) and s[i+1].isdigit(): e=int(s[i+1]); i+=1
        m[c]+=e; i+=1
    return tuple(m)
def run(spec):
    t0=time.time()
    t=[mono(s) for s in spec]
    d=2*len(atoms(t))
    t=pad(t,d); P=Poset(t)
    i=P.idx[(pad([mono('u2v')],d)[0],)]
    ps=partners2(t,d)
    tot=0; non=0; detail=[]
    for c in ps:
        Q=Poset(c); fs=isos(P,Q)
        tot+=len(fs)
        k=sum(1 for f in fs if not Q.simple(f[i]))
        non+=k
        if k: detail.append((showe(c),k))
    print('t={%s}'%','.join(spec),'|down|=%d'%P.n,'partners=%d'%len(ps),'isos=%d'%tot,'cross(u2v->nonsimple)=%d'%non, detail, '%.1fs'%(time.time()-t0), flush=True)
    return non
groups = {
 'a-excluded': [['u2v','u3'],['u2v','uvc']],
 'a-allowed': [['u2v','u2'],['u2v','uv'],['u2v','uv2'],['u2v','u2c'],['u2v','u2v']],
 'b': [['u2v','u2c2'],['u2v','uv3'],['u2v','u2cd']],
 'd': [['u2v','uv2','v2'],['u2v','u2c','uc']],
}
types=['u2','uv','uv2','u2c','u2v']
pairs=[]
for i in range(5):
    for j in range(i,5):
        pairs.append(['u2v',types[i],types[j]])
pairs.append(['u2v','u2c','u2d'])
groups['c']=pairs
which = sys.argv[1:] or list(groups)
for g in which:
    print('==',g, flush=True)
    for spec in groups[g]: run(spec)
