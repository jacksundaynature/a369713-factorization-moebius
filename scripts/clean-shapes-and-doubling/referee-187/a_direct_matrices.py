import sys,json,time,gc,collections,resource,random
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from a_posets import bits

def reduce_matrix(cols,nrows):
    rows=[set() for _ in range(nrows)]
    for j,c in enumerate(cols):
        for r in c: rows[r].add(j)
    queue=collections.deque(range(len(cols))); units=0
    while queue:
        j=queue.popleft(); col=cols[j]
        if not col:continue
        opts=[r for r,v in col.items() if abs(v)==1]
        if not opts:continue
        r=min(opts,key=lambda r:len(rows[r]));p=col[r]
        for k in list(rows[r]):
            if k==j:continue
            other=cols[k];q=other[r]*p
            for s,v in col.items():
                new=other.get(s,0)-q*v
                if new:
                    if s not in other: rows[s].add(k)
                    other[s]=new
                elif s in other:
                    del other[s];rows[s].remove(k)
            if other:queue.append(k)
        for s in col:rows[s].remove(j)
        cols[j]=None;units+=1
    nonzero=[c for c in cols if c]; rs=sorted({r for c in nonzero for r in c});ri={r:i for i,r in enumerate(rs)}
    mat=sp.zeros(len(rs),len(nonzero))
    for j,col in enumerate(nonzero):
        for r,v in col.items():mat[ri[r],j]=v
    if rs and nonzero:
        s=smith_normal_form(mat,domain=ZZ);diag=[abs(int(s[i,i])) for i in range(min(s.shape)) if s[i,i]]
    else:diag=[]
    # Every surviving entry is divisible by every extracted unit; the residual Smith form completes the full Smith form.
    return units+len(diag),[v for v in diag if v>1],units,mat.shape

def faces_dimension(up,active,k):
    def rec(face,available):
        if len(face)==k:
            yield face; return
        for x in bits(available):yield from rec(face+(x,),up[x]&active)
    return rec((),active)

def run(key):
    t=time.monotonic(); data=json.load(open('a_poset_'+key+'.json'));up=list(map(int,data['up'])); active=int(data['active']);f=data['result']['fvector']
    previous={():0}; records=[]
    for d,n in enumerate(f):
        current={s:i for i,s in enumerate(faces_dimension(up,active,d+1))}
        cols=[{previous[s[:i]+s[i+1:]]:(-1)**i for i in range(d+1)} for s in current]
        nrows=len(previous);previous=current
        rank,tor,units,residual=reduce_matrix(cols,nrows)
        rec=dict(d=d,rows=nrows,cols=n,rank=rank,torsion=tor,unit_pivots=units,residual_shape=residual)
        records.append(rec);del cols;gc.collect()
        print(key,rec,'secs',time.monotonic()-t,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    result={}
    for d,n in enumerate(f):
        rank=n-records[d]['rank']-(records[d+1]['rank'] if d+1<len(f) else 0)
        tor=records[d+1]['torsion'] if d+1<len(f) else []
        if rank or tor:result[d]=dict(rank=rank,torsion=tor)
    out=dict(shape=data['result']['shape'],fvector=f,homology=result,matrices=records,seconds=time.monotonic()-t,maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    json.dump(out,open('a_plain_'+key+'.json','w'));print('RESULT',json.dumps(out),flush=True)

if __name__=='__main__':
    if sys.argv[1]=='test':
        rng=random.Random(187)
        for case in range(300):
            nr=rng.randrange(1,9);nc=rng.randrange(1,9);a=[[rng.randrange(-5,6) for j in range(nc)] for i in range(nr)]
            rank,tor,_,_=reduce_matrix([{i:a[i][j] for i in range(nr) if a[i][j]} for j in range(nc)],nr)
            s=smith_normal_form(sp.Matrix(a),domain=ZZ);diag=[abs(int(s[i,i])) for i in range(min(s.shape)) if s[i,i]]
            assert rank==len(diag) and tor==[x for x in diag if x>1]
        print('300 matrix Smith comparisons PASS')
    else:
        for key in sys.argv[1:]:run(key)
