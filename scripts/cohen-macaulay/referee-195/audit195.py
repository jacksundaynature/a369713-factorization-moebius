"""Independent definition-based posets and exact integral homology audit."""
import itertools as it
import functools, json, sys, time, resource, signal
from pathlib import Path

ROOT = Path(__file__).parent
signal.signal(signal.SIGALRM, lambda *a: (_ for _ in ()).throw(TimeoutError('run exceeded 1100 seconds')))
signal.alarm(1100)
def memory_check():
    assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 3500*1024**2, 'memory guard'

def bits(n):
    while n:
        b=n & -n; yield b.bit_length()-1; n-=b

@functools.lru_cache(None)
def partitions(total, floor=None):
    if not any(total): return ((),)
    if floor is None: floor=(0,)*len(total)
    out=[]
    for b in it.product(*(range(x+1) for x in total)):
        if b < floor or not any(b): continue
        rem=tuple(x-y for x,y in zip(total,b))
        for tail in partitions(rem,b): out.append((b,)+tail)
    return tuple(out)

def merged(p):
    for i in range(len(p)):
        for j in range(i):
            yield tuple(sorted(p[:j]+p[j+1:i]+p[i+1:]+(tuple(a+b for a,b in zip(p[i],p[j])),)))

class Poset:
    def __init__(self, shape):
        self.shape=shape
        self.p=sorted(partitions(tuple(shape)),key=lambda p:(-len(p),p))
        self.idx={p:i for i,p in enumerate(self.p)}
        self.n=len(self.p); self.up=[0]*self.n; self.down=[0]*self.n
        for i in range(self.n-1,-1,-1):
            u=0
            for q in merged(self.p[i]):
                j=self.idx[q]; u |= (1<<j)|self.up[j]
            self.up[i]=u
            for j in bits(u): self.down[j] |= 1<<i
        self.adj=[self.up[i]|self.down[i]|(1<<i) for i in range(self.n)]

    def mobius(self,i,j):
        vals={i:1}
        for k in bits(self.up[i]&self.down[j]):
            vals[k]=-sum(v for a,v in vals.items() if (self.down[k]>>a)&1)
        return -sum(vals.values())

    def reduce(self,mask):
        # A dominated vertex in a flag complex can be retracted onto its dominator.
        changed=True
        while changed:
            changed=False
            for x in bits(mask):
                nx=self.adj[x]&mask
                for y in bits(nx & ~(1<<x)):
                    if nx & ~self.adj[y] == 0:
                        mask ^= 1<<x; changed=True; break
        return mask

def chains(P,mask):
    faces=[ [()] ]
    layer=[(x,) for x in bits(mask)]
    while layer:
        memory_check()
        faces.append(layer)
        layer=[s+(x,) for s in layer for x in bits(P.up[s[-1]]&mask)]
    return faces

def smith_stream(columns, return_pivots=False):
    """Unit column elimination, then exact Smith form on the remaining matrix.

    Every pivot has coefficient 1; elimination is a unimodular column operation.
    A pivot row is cleared from all later columns. Deferred columns are revisited
    after the pass, until no unit remains. The nonunit residual is Smith reduced.
    """
    piv={}; pending=[]
    def reduce_col(c):
        while True:
            choices=[r for r in c if r in piv]
            if not choices: return c
            r=min(choices,key=lambda x:piv[x][0]); a=c[r]
            for s,b in piv[r][1].items():
                v=c.get(s,0)-a*b
                if v: c[s]=v
                elif s in c: del c[s]
    for original in columns:
        if len(piv)%10000==0: memory_check()
        c=reduce_col(dict(original))
        if not c: continue
        units=[r for r,a in c.items() if abs(a)==1]
        if units:
            r=max(units); a=c[r]
            piv[r]=(len(piv),{s:v*a for s,v in c.items()})
        else: pending.append(c)
    while pending:
        nxt=[]; before=len(piv)
        for c in pending:
            c=reduce_col(c)
            if not c: continue
            units=[r for r,a in c.items() if abs(a)==1]
            if units:
                r=max(units); a=c[r]
                piv[r]=(len(piv),{s:v*a for s,v in c.items()})
            else: nxt.append(c)
        pending=nxt
        if len(piv)==before: break
    rank=len(piv); tors=[]
    if pending:
        from sympy import ZZ, Matrix
        from sympy.matrices.normalforms import smith_normal_form
        rows=sorted(set().union(*(c.keys() for c in pending)))
        assert len(rows)*len(pending)<4000000, ('large residual',len(rows),len(pending))
        mat=Matrix([[c.get(r,0) for c in pending] for r in rows])
        d=smith_normal_form(mat,domain=ZZ)
        inv=[abs(int(d[i,i])) for i in range(min(d.shape)) if d[i,i]]
        rank+=len(inv); tors=[a for a in inv if a!=1]
    return (rank,tors,set(piv)) if return_pivots else (rank,tors)

def homology(P,mask,raw=False,clearing=True):
    if not raw: mask=P.reduce(mask)
    faces=chains(P,mask); nums=list(map(len,faces)); ranks=[0]*(len(faces)+1); tors=[[] for _ in ranks]
    clear=set()
    for d in range(len(faces)-1,0,-1):
        index={s:i for i,s in enumerate(faces[d-1])}
        def columns():
            for k,s in enumerate(faces[d]):
                if clearing and k in clear: continue
                yield {index[s[:j]+s[j+1:]]:(1 if j%2==0 else -1) for j in range(len(s))}
        r,t,piv=smith_stream(columns(),return_pivots=True)
        ranks[d]=r; tors[d]=t; clear=piv
    groups={str(i-1):{'free':nums[i]-ranks[i]-ranks[i+1], 'torsion':tors[i+1]}
            for i in range(len(nums)) if nums[i]-ranks[i]-ranks[i+1] or tors[i+1]}
    return {'groups':groups,'faces':nums[1:],'boundary_ranks':ranks[1:-1],
            'euler':-1+sum((-1)**i*n for i,n in enumerate(nums[1:])), 'vertices_after':bin(mask).count('1')}

def homology_mod(P,mask,prime=1000003):
    mask=P.reduce(mask); faces=chains(P,mask); nums=list(map(len,faces))
    ranks=[0]*(len(nums)+1); clear=set()
    for d in range(len(nums)-1,0,-1):
        index={s:i for i,s in enumerate(faces[d-1])}; piv={}
        for k,s in enumerate(faces[d]):
            if k in clear:continue
            c={index[s[:j]+s[j+1:]]:(1 if j%2==0 else prime-1) for j in range(len(s))}
            while c:
                r=max(c)
                if r not in piv:
                    a=pow(c[r],prime-2,prime);piv[r]={j:v*a%prime for j,v in c.items()};break
                a=c[r]
                for j,v in piv[r].items():
                    t=(c.get(j,0)-a*v)%prime
                    if t:c[j]=t
                    else:c.pop(j,None)
            if len(piv)%10000==0:memory_check()
        ranks[d]=len(piv);clear=set(piv)
    return {'groups':{str(i-1):{'free':nums[i]-ranks[i]-ranks[i+1],'torsion':[]} for i in range(len(nums)) if nums[i]-ranks[i]-ranks[i+1]},
            'faces':nums[1:],'boundary_ranks':ranks[1:-1],
            'euler':-1+sum((-1)**i*n for i,n in enumerate(nums[1:])),'prime':prime}

def run_all(shape,modular=False,morse=False):
    start=time.monotonic(); P=Poset(shape); cache={}; count=0; bad=[]; totalcells=0
    suffix=('_mod' if modular else '_morse' if morse else '')
    if morse:
        from morse195 import morse_homology
    with (ROOT/('records_'+''.join(map(str,shape))+suffix+'.jsonl')).open('w') as f:
        for u in range(P.n):
            for v in bits(P.up[u]):
                count+=1; dim=len(P.p[u])-len(P.p[v])-2
                mask=P.up[u]&P.down[v]; red=P.reduce(mask)
                if red not in cache:
                    cache[red]=homology_mod(P,red) if modular else morse_homology(P,red) if morse else homology(P,red,raw=True)
                h=cache[red]; mu=P.mobius(u,v)
                assert h['euler']==mu,(u,v,h,mu)
                lower={k:g for k,g in h['groups'].items() if int(k)<dim}
                if lower: bad.append({'u':u,'v':v,'dim':dim,'homology':h['groups']})
                f.write(json.dumps({'u':u,'v':v,'dimension':dim,'homology':h['groups'],'mu':mu})+'\n')
            if u%100==0: print('progress',shape,u,P.n,count,flush=True)
    out={'shape':shape,'elements':P.n,'intervals':count,'distinct_reductions':len(cache),
         'bad_integral':bad,'seconds':time.monotonic()-start,'rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    out['coefficients']='F_1000003' if modular else 'Z'
    (ROOT/('all_'+''.join(map(str,shape))+suffix+'.json')).write_text(json.dumps(out,indent=2))
    print(json.dumps(out),flush=True)

if __name__=='__main__':
    run_all(tuple(map(int,sys.argv[1].split(','))),modular='--mod' in sys.argv,morse='--morse' in sys.argv)
