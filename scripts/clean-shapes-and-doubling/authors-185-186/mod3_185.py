"""Exact finite-field backup for the two large fourth-row checks."""
import collections,json,signal,sys,time,resource
from homology185 import Chain,make_poset,beat_core,filtered_complex,mobius


class Mod3(Chain):
    @staticmethod
    def balanced(v):
        return (v+1)%3-1

    def add(self,degree,label,boundary):
        bd={g:self.balanced(v) for g,v in boundary.items() if v%3}
        return super().add(degree,label,bd)

    def setentry(self,c,r,value):
        return super().setentry(c,r,self.balanced(value))

    def check(self):
        for c,bd in self.d.items():
            z=collections.defaultdict(int)
            for b,v in bd.items():
                assert self.deg[b]+1==self.deg[c]
                for a,w in self.d[b].items():z[a]+=v*w
            assert all(v%3==0 for v in z.values())


def run(shape):
    start=time.monotonic()
    E,L,U=make_poset(shape)
    core,removed=beat_core(L,U)
    C,peaks=filtered_complex(E,L,core,chain_factory=Mod3)
    C.reduce()
    C.check()
    assert all(not d for d in C.d.values())
    betti=dict(collections.Counter(C.deg.values()))
    assert sum((-1)**k*v for k,v in betti.items())==mobius(L)
    return dict(shape=shape,prime=3,betti=betti,seconds=time.monotonic()-start,rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                core_vertices=len(core),poset_size=len(E))


if __name__=='__main__':
    a=int(sys.argv[1])
    signal.alarm(840)
    r=run((a,4))
    signal.alarm(0)
    with open('mod3_185.jsonl','a') as f:f.write(json.dumps(r)+'\n')
    print(json.dumps(r),flush=True)
