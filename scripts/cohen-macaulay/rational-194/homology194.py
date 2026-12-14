"""Exact integral sanity checks for the proof, including a larger double-block interval."""
import sys,json,time,signal,resource,math,itertools
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-183','../REQ-187','../REQ-190']
from topology import *
from audit import beat
from a_homology import filtered
from verify194 import setparts,source_product
signal.alarm(900)

def from_squarefree_top(m):
    # Directly enumerate two set partitions, forget which copy they came from.
    parts=setparts(m);ps=sorted({tuple(sorted(a+b)) for a in parts for b in parts},key=lambda p:(-len(p),p))
    idx={p:i for i,p in enumerate(ps)};N=len(ps)
    up=[0]*N
    for i in range(N-1,-1,-1):
        p=ps[i];up[i]=1<<i
        for a in range(len(p)):
            for b in range(a):
                if p[a]&p[b]:continue
                q=tuple(sorted([x for k,x in enumerate(p) if k not in (a,b)]+[p[a]|p[b]]))
                if q in idx:up[i]|=up[idx[q]]
    down=[0]*N
    for i in range(N):
        for j in bits(up[i]):down[j]|=1<<i
    class Obj:pass
    P=Obj();P.up=up;P.down=down;P.N=N
    return P,ps

def check_L(m):
    start=time.monotonic();P,ps=from_squarefree_top(m);N=P.N
    active=beat(P,((1<<N)-1)^1^(1<<(N-1)))
    print('START L',m,N,'core',bin(active).count('1'),flush=True)
    ans=filtered(dict(up=[x^(1<<i) for i,x in enumerate(P.up)],down=[x^(1<<i) for i,x in enumerate(P.down)],active=active))
    pred=(math.factorial(m-1)**2+(-1)**(m-1)*math.factorial(m-1))//2
    H=ans['homology'];assert H.get(2*m-4,{}).get('rank',0)==pred
    assert all(d==2*m-4 or a['rank']==0 for d,a in H.items())
    assert all(t&(t-1)==0 for a in H.values() for t in a['torsion'])
    ans.update(m=m,nodes=N,core_nodes=bin(active).count('1'),predicted_top=pred,seconds=time.monotonic()-start,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    json.dump(ans,open('L_'+str(m)+'.json','w'),indent=2);print(json.dumps(ans),flush=True)
    return ans
if __name__=='__main__':
    for s in sys.argv[1:]:check_L(int(s))
