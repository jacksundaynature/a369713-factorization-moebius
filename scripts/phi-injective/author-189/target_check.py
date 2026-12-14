"""Recompute target Betti upper bounds using filtered integer cancellations."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../../clean-shapes-and-doubling/referee-187')
from a_posets import make_poset,core,bits
from a_homology import Complex
from comb_rank import rank
import json,time,resource,signal,collections
from fractions import Fraction

def rank_Q(rows):
    piv={}
    for row in rows:
        v={j:Fraction(a) for j,a in row.items() if a}
        while v:
            j=min(v);a=v[j]
            if j not in piv:
                piv[j]={k:b/a for k,b in v.items()};break
            for k,b in piv[j].items():
                z=v.get(k,0)-a*b
                if z:v[k]=z
                else:v.pop(k,None)
    return len(piv)


def run(mu):
    signal.alarm(840); start=time.monotonic(); shape=mu+(2,)
    ps,up,down=make_poset(shape); active,deleted=core(up,down)
    C=Complex(); C.add(-1,{},-1)
    for x in bits(active):
        lo=down[x]&active
        below=[g for g in C.b if C.label[g]==-1 or lo>>C.label[g]&1]
        copies={g:C.add(C.dim[g]+1,{},x) for g in below}
        for g,h in copies.items():
            col={g:1}
            for r,v in C.b[g].items():col[copies[r]]=-v
            C.b[h]=col
            for r in col:C.c[r].add(h)
        C.simplify(list(copies.values()))
    C.square(); C.simplify(); C.square()
    groups=collections.defaultdict(list)
    for c,d in C.dim.items():groups[d].append(c)
    ranks={d:rank([C.b[c] for c in cs],1000003)[0] for d,cs in groups.items()}
    ranks_q={d:rank_Q([C.b[c] for c in cs]) for d,cs in groups.items()}
    assert ranks_q==ranks
    betti={d:len(cs)-ranks_q[d]-ranks_q.get(d+1,0) for d,cs in groups.items()}
    betti={d:v for d,v in betti.items() if v}
    val=[]
    for i in range(len(ps)):
        val.append(1 if i==0 else -sum(val[j] for j in bits(down[i])))
    assert sum((-1)**d*b for d,b in betti.items())==val[-1]
    result=dict(mu=mu,shape=shape,poset_size=len(ps),beat_deletions=len(deleted),constructed=C.next,remaining=len(C.b),residual_nonzeros=sum(map(len,C.b.values())),betti_mod_p=betti,betti_Q=betti,prime=1000003,mobius=val[-1],seconds=time.monotonic()-start,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    json.dump(result,open('target_'+'_'.join(map(str,mu))+'.json','w'),indent=2)
    print(json.dumps(result),flush=True);signal.alarm(0)
if __name__=='__main__':
    for arg in sys.argv[1:]:run(tuple(map(int,arg.split(','))))
