"""Independent exact computations for REQ-183. No external input data used."""
from functools import lru_cache
from collections import Counter, defaultdict, deque
from itertools import combinations
import json, time, math, argparse


def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x-=b


def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def canon(p): return tuple(sorted(p))
def merge(p,i,j): return canon([v for k,v in enumerate(p) if k not in (i,j)]+[add(p[i],p[j])])
def intparts(n,hi=None):
    if n==0:
        yield ()
    else:
        for a in range(min(n,hi or n),0,-1):
            for t in intparts(n-a,a): yield (a,)+t

def bottom(shape):
    return canon([tuple(int(j==i) for j in range(len(shape))) for i,m in enumerate(shape) for _ in range(m)])

class Poset:
    def __init__(self,W):
        found={W}; todo=[W]; edges={}
        for p in todo:
            es={merge(p,i,j) for i in range(len(p)) for j in range(i)}
            edges[p]=es
            for q in es:
                if q not in found: found.add(q); todo.append(q)
        self.p=sorted(found,key=lambda p:(-len(p),p)); self.idx={p:i for i,p in enumerate(self.p)}
        self.N=len(self.p); self.top=self.N-1; self.cov=[]
        for p in self.p: self.cov.append(tuple(sorted(self.idx[q] for q in edges[p])))
        self.up=[0]*self.N
        for i in range(self.N-1,-1,-1):
            self.up[i]=1<<i
            for j in self.cov[i]: self.up[i]|=self.up[j]
        self.down=[0]*self.N
        for i in range(self.N):
            for j in bits(self.up[i]): self.down[j]|=1<<i
        self.rank=[len(W)-len(p) for p in self.p]
        self.mu={}
    def interval(self,i,j): return self.up[i]&self.down[j]&~((1<<i)|(1<<j))
    def mobius(self,i,j):
        if (i,j) not in self.mu:
            vals={i:1}
            for k in bits(self.up[i]&self.down[j]&~(1<<i)):
                vals[k]=-sum(vals[h] for h in bits(self.down[k]&self.up[i]&~(1<<k)))
            self.mu[i,j]=vals[j]
        return self.mu[i,j]

H_CACHE={}
RAW_STATS=Counter()

def simplicial_homology(P,mask):
    """Reduced integral homology by exact unit cancellation and residual SNF.
    Row/column cancellation changes the entire based chain complex, not ranks mod p.
    """
    vs=list(bits(mask)); loc={v:i for i,v in enumerate(vs)}
    sig=tuple(sum(1<<loc[w] for w in bits(P.up[v]&mask) if w!=v) for v in vs)
    if sig in H_CACHE: return H_CACHE[sig]
    RAW_STATS['distinct_complexes']+=1
    # Enumerate all chains, including the empty chain in degree -1.
    faces=[()]; dims=[-1]; ids={():0}
    def extend(c,allowed):
        for v in bits(allowed):
            f=c+(v,); ids[f]=len(faces); faces.append(f); dims.append(len(f)-1)
            extend(f,P.up[v]&mask&~(1<<v))
    extend((),mask)
    RAW_STATS['max_faces']=max(RAW_STATS['max_faces'],len(faces))
    RAW_STATS['total_faces']+=len(faces)
    bd=[{} for _ in faces]; cob=[{} for _ in faces]
    for j,c in enumerate(faces):
        for k in range(len(c)):
            i=ids[c[:k]+c[k+1:]]; a=(-1)**k
            bd[j][i]=a; cob[i][j]=a
    del ids, faces
    active=set(range(len(bd)))
    # Sparse algebraic elementary collapses. Pick a unit of small fill-in cost.
    heap=[]
    import heapq
    def queue(c):
        if c in active:
            units=[r for r,a in bd[c].items() if abs(a)==1]
            if units:
                r=min(units,key=lambda r:len(cob[r]))
                heapq.heappush(heap,((len(bd[c])-1)*(len(cob[r])-1),c,r))
    for c in range(len(bd)): queue(c)
    while heap:
        _,c,r=heapq.heappop(heap)
        if c not in active: continue
        if r not in active or abs(bd[c].get(r,0))!=1:
            queue(c)
            continue
        unit=bd[c][r]; col=bd[c].copy(); row=cob[r].copy()
        changed=set()
        for j,a in row.items():
            if j==c: continue
            t=a*unit
            for i,b in col.items():
                val=bd[j].get(i,0)-t*b
                if val: bd[j][i]=val; cob[i][j]=val
                else: bd[j].pop(i,None); cob[i].pop(j,None)
            changed.add(j)
        # After the column basis change, the coefficient of c in every
        # higher boundary is zero by d squared = 0; discard that coordinate.
        for h in list(cob[c]): bd[h].pop(c,None)
        for i in list(bd[c]): cob[i].pop(c,None)
        for i in list(bd[r]): cob[i].pop(r,None)
        for j in list(cob[r]): bd[j].pop(r,None)
        active.remove(c); active.remove(r)
        bd[c].clear(); bd[r].clear(); cob[c].clear(); cob[r].clear()
        for j in changed: queue(j)
    assert not any(abs(a)==1 for c in active for a in bd[c].values())
    counts=Counter(dims[c] for c in active)
    ranks=Counter(); tors=defaultdict(list)
    # In a chain complex of free abelian groups, torsion H_(d-1) is exactly
    # the nonunit invariant factors of d_d. Free ranks use adjacent ranks.
    for d in sorted(counts):
        cols=[c for c in active if dims[c]==d and bd[c]]
        if not cols: continue
        rows=sorted({r for c in cols for r in bd[c]}); rid={r:i for i,r in enumerate(rows)}
        from sympy import zeros, ZZ
        from sympy.matrices.normalforms import smith_normal_form
        M=zeros(len(rows),len(cols))
        for j,c in enumerate(cols):
            for r,a in bd[c].items(): M[rid[r],j]=a
        S=smith_normal_form(M,domain=ZZ)
        diag=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
        ranks[d]=len(diag); tors[d-1]=[a for a in diag if a>1]
    H={}
    for d in set(counts)|set(tors):
        free=counts[d]-ranks[d]-ranks[d+1]; tt=tuple(tors[d])
        assert free>=0
        if free or tt: H[d]=(free,tt)
    H_CACHE[sig]=H
    return H

def plus_shift(Hs):
    out={}
    for H in Hs:
        for d,(f,t) in H.items():
            f0,t0=out.get(d+1,(0,()))
            out[d+1]=(f0+f,tuple(sorted(t0+t)))
    return out

def interval_homologies(P,verify=True,skip_pairs=frozenset()):
    """For marked intervals verify every closure-map premise before recurrence.
    If every marked block is fixed, the original induced interval is computed
    directly. Otherwise a growing marking supplies the verified recurrence.
    """
    total=tuple(sum(b[c] for b in P.p[0]) for c in range(len(P.p[0][0])))
    marks=[c for c,m in enumerate(total) if m==1]
    markblock={c:[next(b for b in p if b[c]) for p in P.p] for c in marks}
    stats=Counter(); memo={}
    def hom(i,j):
        if (i,j) in memo:return memo[i,j]
        rank=P.rank[j]-P.rank[i]; mask=P.interval(i,j)
        if rank==1: H={-1:(1,())}; stats['rank_one']+=1
        elif rank==2: H={0:(bin(mask).count("1")-1,())} if bin(mask).count("1")>1 else {}; stats['rank_two']+=1
        else:
            # The recurrence is valid whenever some globally unique colour grows.
            growing=[c for c in marks if markblock[c][i]!=markblock[c][j]]
            if growing:
                c=growing[0]; w=markblock[c][i]
                atoms=[a for a in P.cov[i] if (P.up[a]>>j)&1 and markblock[c][a]!=w]
                D=mask & ~sum(1<<a for a in atoms)
                def det(k):
                    p=list(P.p[k]); b=markblock[c][k]
                    p.remove(b); p.append(w)
                    if b!=w: p.append(sub(b,w))
                    return P.idx[canon(p)]
                q=det(j)
                if verify:
                    assert D and (D>>q)&1
                    dd={k:det(k) for k in bits(D)}
                    for k,t in dd.items():
                        assert (D>>t)&1 and (P.up[t]>>k)&1 and (P.up[t]>>q)&1
                        assert dd[t]==t
                        for l in P.cov[k]:
                            if (D>>l)&1: assert (P.up[t]>>dd[l])&1
                    assert set(atoms)=={k for k in bits(mask) if det(k)==i}
                H=plus_shift(hom(a,j) for a in atoms); stats['pointed_recurrence']+=1
            else:
                H=simplicial_homology(P,mask); stats['direct_integral']+=1
        # Independent Mobius check on each resulting integral answer.
        euler=sum((-1 if d%2 else 1)*f for d,(f,t) in H.items())
        if verify: assert euler==P.mobius(i,j),(P.p[i],P.p[j],H,euler,P.mobius(i,j))
        memo[i,j]=H
        return H
    bad=[]; hist=Counter()
    for i in range(P.N):
        for j in bits(P.up[i]&~(1<<i)):
            if (i,j) in skip_pairs: continue
            H=hom(i,j); rank=P.rank[j]-P.rank[i]
            if any(d!=rank-2 for d in H):
                bad.append({'lower':P.p[i],'upper':P.p[j],'rank':rank,'homology':H})
            hist[rank]+=1
    return memo,bad,stats,hist


def matching(P,chain,lo=0,mark=-1):
    """Augmented acyclic face matching, for an upper interval with unique mark."""
    if len(P.p[lo])==2: assert not chain; return None
    w=next(b for b in P.p[lo] if b[mark])
    if chain and chain[0] in P.cov[lo] and next(b for b in P.p[chain[0]] if b[mark])!=w:
        tail=matching(P,chain[1:],chain[0],mark)
        return None if tail is None else (chain[0],)+tail
    pivot=next((k for k in chain if next(b for b in P.p[k] if b[mark])!=w),None)
    if pivot is not None:
        p=list(P.p[pivot]); b=next(b for b in p if b[mark]); p.remove(b); p.extend((w,sub(b,w))); t=P.idx[canon(p)]
    else:
        remainder=tuple(sum(b[c] for b in P.p[lo] if b!=w) for c in range(len(w)))
        t=P.idx[canon((w,remainder))]
    return tuple(sorted(set(chain)^{t}))


def check_matching(P,mark):
    mask=P.interval(0,P.top); faces=[()]
    def walk(c,allowed):
        for v in bits(allowed):
            f=c+(v,); faces.append(f); walk(f,P.up[v]&mask&~(1<<v))
    walk((),mask)
    ids={c:i for i,c in enumerate(faces)}; partner=[]; critical=[]
    for i,c in enumerate(faces):
        m=matching(P,c,mark=mark)
        if m is None: partner.append(-1); critical.append(c)
        else:
            assert m in ids and len(set(c)^set(m))==1
            assert matching(P,m,mark=mark)==c
            partner.append(ids[m])
    # Kahn's algorithm on the full directed augmented Hasse diagram.
    deg=[0]*len(faces)
    for j,c in enumerate(faces):
        for k in range(len(c)):
            i=ids[c[:k]+c[k+1:]]
            if partner[j]==i: deg[j]+=1
            else:deg[i]+=1
    todo=deque(i for i,d in enumerate(deg) if d==0); seen=0
    while todo:
        i=todo.popleft(); seen+=1; c=faces[i]
        for k in range(len(c)):
            j=ids[c[:k]+c[k+1:]]
            if partner[i]!=j:
                deg[j]-=1
                if deg[j]==0:todo.append(j)
        j=partner[i]
        if j>=0 and len(faces[j])>len(c):
            deg[j]-=1
            if deg[j]==0:todo.append(j)
    assert seen==len(faces),('cycle',seen,len(faces))
    W=P.p[0]; mult=Counter(b for b in W if not b[mark]); count=math.factorial(len(W)-1)
    for m in mult.values():count//=math.factorial(m)
    assert len(critical)==count
    assert all(len(c)==len(W)-2 for c in critical)
    return {'faces_including_empty':len(faces),'critical_top':len(critical),'acyclic':True}


def run(shape,match_limit=6,all_intervals=True):
    start=time.monotonic(); P=Poset(bottom(shape)); out={'shape':shape,'nodes':P.N}
    if all_intervals:
        memo,bad,stats,hist=interval_homologies(P)
        out.update(intervals=len(memo),bad=bad,methods=dict(stats),ranks=dict(hist),full_homology=memo.get((0,P.top)))
    if sum(shape)<=match_limit and sum(shape)>=2:
        out['matching']=check_matching(P,shape.index(1))
    out['seconds']=round(time.monotonic()-start,3)
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--max-n',type=int,default=8); ap.add_argument('--shape'); ap.add_argument('--match-limit',type=int,default=6); ap.add_argument('--output',default='results.jsonl'); ap.add_argument('--matching-only',action='store_true'); args=ap.parse_args()
    shapes=[tuple(map(int,args.shape.split(',')))] if args.shape else [s for n in range(2,args.max_n+1) for s in intparts(n) if 1 in s]
    with open(args.output,'w') as f:
        for shape in shapes:
            out=run(shape,args.match_limit,not args.matching_only)
            f.write(json.dumps(out)+'\n'); f.flush()
            print(json.dumps({k:v for k,v in out.items() if k!='bad'}), 'bad_count',len(out.get('bad',[])),flush=True)
        print('RAW_STATS',dict(RAW_STATS),flush=True)
