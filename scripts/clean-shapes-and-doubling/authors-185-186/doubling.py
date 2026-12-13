"""Exact finite-poset and orbit-chain computations for REQ-186."""
import sys
sys.dont_write_bytecode=True
import itertools as it, collections as co, math, json, time, heapq, argparse
from functools import lru_cache

def canon(p): return tuple(sorted(p))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def bits(b):
    while b:
        t=b&-b; yield t.bit_length()-1; b-=t

def bottom(shape):
    return canon(tuple(int(i==j) for i in range(len(shape))) for j,v in enumerate(shape) for _ in range(v))
class Poset:
    def __init__(self,W):
        seen={W}; todo=[W]; ed={}
        for p in todo:
            es={canon([b for k,b in enumerate(p) if k not in (i,j)]+[add(p[i],p[j])]) for i in range(len(p)) for j in range(i)}
            ed[p]=es
            for q in es:
                if q not in seen: seen.add(q); todo.append(q)
        self.p=sorted(seen,key=lambda p:(-len(p),p)); self.idx={p:i for i,p in enumerate(self.p)}; self.N=len(self.p)
        self.up=[0]*self.N; self.down=[0]*self.N
        for i in range(self.N-1,-1,-1):
            self.up[i]=1<<i
            for q in ed[self.p[i]]: self.up[i]|=self.up[self.idx[q]]
        for i,u in enumerate(self.up):
            for j in bits(u): self.down[j]|=1<<i
        self.proper=((1<<self.N)-1)^1^(1<<(self.N-1))
    def mu(self,mask=None):
        mask=(1<<self.N)-1 if mask is None else mask
        val={}
        for i in bits(mask): val[i]=1 if not val else -sum(val[j] for j in bits(self.down[i]&mask&~(1<<i)))
        return val[max(val)]

def beat(P,mask,tau=None):
    removed=0
    while True:
        change=False
        for i in list(bits(mask)):
            if not(mask>>i&1):continue
            for rel,opp in ((P.down,P.up),(P.up,P.down)):
                s=rel[i]&mask&~(1<<i)
                if not s:continue
                j=max(bits(s)) if rel is P.down else min(bits(s))
                if s&~rel[j]:continue
                orb={i} if tau is None else {i,tau[i]}
                assert j not in orb
                for k in orb: mask&=~(1<<k)
                removed+=len(orb); change=True; break
        if not change:return mask,removed

def faces(P,mask,tau=None):
    fs=[()]
    def visit(c,allow):
        for i in bits(allow):
            cc=c+(i,)
            if tau is None or cc<=tuple(tau[j] for j in cc):fs.append(cc)
            visit(cc,P.up[i]&mask&~(1<<i))
    visit((),mask)
    return fs

def homology(P,mask=None,tau=None,reduce=True):
    mask=P.proper if mask is None else mask
    original=bin(mask).count("1")
    if reduce:mask,rm=beat(P,mask,tau)
    fs=faces(P,mask,tau); ids={c:i for i,c in enumerate(fs)}; dims=[len(c)-1 for c in fs]
    bd=[{} for _ in fs]; cob=[{} for _ in fs]
    for j,c in enumerate(fs):
        for k in range(len(c)):
            f=c[:k]+c[k+1:]
            if tau is not None:f=min(f,tuple(tau[v] for v in f))
            i=ids[f]; a=(-1)**k; bd[j][i]=bd[j].get(i,0)+a
        for i,a in bd[j].items():cob[i][j]=a
    size=len(fs); fvector=dict(co.Counter(dims));del fs,ids
    # Check every boundary square before exact integer elimination.
    for j,col in enumerate(bd):
        if dims[j]<1:continue
        sq=co.Counter()
        for i,a in col.items():
            for h,b in bd[i].items():sq[h]+=a*b
        assert not any(sq.values())
    active=set(range(size)); heap=[]
    def queue(c):
        if c not in active:return
        us=[r for r,a in bd[c].items() if abs(a)==1]
        if us:
            r=min(us,key=lambda r:len(cob[r]));heapq.heappush(heap,((len(bd[c])-1)*(len(cob[r])-1),c,r))
    for c in active:queue(c)
    while heap:
        _,c,r=heapq.heappop(heap)
        if c not in active:continue
        if r not in active or abs(bd[c].get(r,0))!=1:queue(c);continue
        u=bd[c][r]; col=bd[c].copy(); row=cob[r].copy(); changed=[]
        for j,a in row.items():
            if j==c:continue
            for i,b in col.items():
                v=bd[j].get(i,0)-a*u*b
                if v:bd[j][i]=v;cob[i][j]=v
                else:bd[j].pop(i,None);cob[i].pop(j,None)
            changed.append(j)
        for h in list(cob[c]):bd[h].pop(c,None)
        for i in list(bd[c]):cob[i].pop(c,None)
        for i in list(bd[r]):cob[i].pop(r,None)
        for j in list(cob[r]):bd[j].pop(r,None)
        active.remove(c);active.remove(r)
        bd[c].clear();bd[r].clear();cob[c].clear();cob[r].clear()
        for j in changed:queue(j)
    assert not any(abs(a)==1 for c in active for a in bd[c].values())
    counts=co.Counter(dims[c] for c in active); ranks=co.Counter();tors={}; residual={}
    from sympy import zeros,ZZ
    from sympy.matrices.normalforms import smith_normal_form
    for d in sorted(counts):
        cols=[c for c in active if dims[c]==d and bd[c]]
        if not cols:continue
        rows=sorted({r for c in cols for r in bd[c]});ri={r:i for i,r in enumerate(rows)}
        mat=zeros(len(rows),len(cols))
        for j,c in enumerate(cols):
            for r,a in bd[c].items():mat[ri[r],j]=a
        residual[d]=mat.shape
        sn=smith_normal_form(mat,domain=ZZ); diag=[abs(int(sn[i,i])) for i in range(min(sn.shape)) if sn[i,i]]
        ranks[d]=len(diag);tors[d-1]=[a for a in diag if a>1]
    H={d:(counts[d]-ranks[d]-ranks[d+1],tors.get(d,[])) for d in set(counts)|set(tors)}
    H={d:v for d,v in H.items() if v[0] or v[1]}
    assert all(v[0]>=0 for v in H.values())
    chi=sum((-1)**d*n for d,n in fvector.items());assert chi==sum((-1)**d*v[0] for d,v in H.items())
    return dict(H=H,vertices=original,core=bin(mask).count("1"),cells=size,fvector=fvector,chi=chi,residual=residual)

def words(mu):
    cnt=list(mu)+[1]
    def rec(w):
        if not any(cnt):yield tuple(w)
        for i,c in enumerate(cnt):
            if c:
                cnt[i]-=1;yield from rec(w+[i]);cnt[i]+=1
    return list(rec([]))
def action(w,y):
    k=w.index(y)+1; a=w[:k-1][::-1]+(y,); b=w[k:];out=co.Counter()
    def sh(i,j,outw,sign):
        if i==len(a) and j==len(b):out[tuple(outw)]+=sign;return
        if i<len(a):sh(i+1,j,outw+[a[i]],sign*((-1)**j))
        if j<len(b):sh(i,j+1,outw+[b[j]],sign)
    sh(0,0,[],(-1)**(k*(k-1)//2))
    return {u:v for u,v in out.items() if v}
def rep(mu):
    ws=words(mu); acts={w:action(w,len(mu)) for w in ws};tr=0
    for w,ac in acts.items():
        tr+=ac.get(w,0);sq=co.Counter()
        for u,a in ac.items():
            for v,b in acts[u].items():sq[v]+=a*b
        assert {u:a for u,a in sq.items() if a}=={w:1}
    pred=0 if any(c%2 for c in mu) else (-1)**(sum(mu)//2)*math.factorial(sum(mu)//2)//math.prod(math.factorial(c//2) for c in mu)
    assert tr==pred
    return dict(rank=len(ws),trace=tr,plus=(len(ws)+tr)//2,minus=(len(ws)-tr)//2)

def run(mu,mode):
    t=time.time();out={'mu':mu,'rep':rep(mu)}
    if mode in ('all','target'):
        Q=Poset(bottom(tuple(mu)+(2,)));out['target_N']=Q.N;out['mobius']=Q.mu();out['Z']=homology(Q)
    if mode in ('all','orbit'):
        P=Poset(bottom(tuple(mu)+(1,1)))
        tau=[P.idx[canon(b[:-2]+(b[-1],b[-2]) for b in p)] for p in P.p]
        fixed=sum(1<<i for i in range(P.N) if tau[i]==i)
        trace=(-1)**(sum(mu)-1)*P.mu(fixed);assert trace==out['rep']['trace']
        out['source_N']=P.N;out['fixed_mobius']=P.mu(fixed);out['Y']=homology(P,tau=tau)
        assert out['Y']['H'].get(sum(mu)-1,(0,[]))[0]==out['rep']['plus']
    out['seconds']=time.time()-t
    return out
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('shape');ap.add_argument('--mode',default='all');ar=ap.parse_args()
    print(json.dumps(run(tuple(map(int,ar.shape.split(','))),ar.mode)),flush=True)
