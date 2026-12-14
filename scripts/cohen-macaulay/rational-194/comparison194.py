"""Direct integral correction-complex checks for together-marked upper endpoints."""
import sys,json,time
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-183','../REQ-187']
from topology import Poset,bottom,bits,canon
from a_homology import Complex

def check(m):
    start=time.monotonic();P=Poset(bottom((2,)*(m-1)+(1,1)));Q=Poset(bottom((2,)*m))
    def rec(p):return canon(tuple(b[:-2])+(b[-2]+b[-1],) for b in p)
    def swap(p):return canon(tuple(b[:-2])+(b[-1],b[-2]) for b in p)
    qi=[Q.idx[rec(p)] for p in P.p];tau=[P.idx[swap(p)] for p in P.p]
    stats={'m':m,'intervals':0,'source_faces':0,'orbit_faces':0,'kernel_generators':0}
    for v in range(1,Q.N):
        if not any(b[-1]==2 for b in Q.p[v]):continue
        lifts=[i for i,k in enumerate(qi) if k==v];assert len(lifts)==1
        mask=P.interval(0,lifts[0]);faces=[()]
        def walk(c,allowed):
            for x in bits(allowed):
                cc=c+(x,);faces.append(cc);walk(cc,P.up[x]&mask&~(1<<x))
        walk((),mask)
        def orb(c):return min(c,tuple(tau[x] for x in c))
        os=sorted({orb(c) for c in faces},key=lambda c:(len(c),c))
        refs={};nonref=[]
        for c in os:
            im=tuple(qi[x] for x in c)
            if im in refs:nonref.append(c)
            else:refs[im]=c
        C=Complex();ids={}
        for c in nonref:
            ref=refs[tuple(qi[x] for x in c)];col={}
            for face,s in [(c,1),(ref,-1)]:
                for k in range(len(face)):
                    a=orb(face[:k]+face[k+1:]);v0=s*(-1)**k
                    if a in ids:col[ids[a]]=col.get(ids[a],0)+v0
            ids[c]=C.add(len(c)-1,{i:v0 for i,v0 in col.items() if v0},0)
        C.square();h,mat=C.homology();assert not h,(m,Q.p[v],h)
        stats['intervals']+=1;stats['source_faces']+=len(faces);stats['orbit_faces']+=len(os);stats['kernel_generators']+=len(nonref)
    stats['seconds']=time.monotonic()-start;print(stats,flush=True);return stats
if __name__=='__main__':
    a=[check(m) for m in (2,3)];json.dump(a,open('comparison_verification.json','w'),indent=2)
