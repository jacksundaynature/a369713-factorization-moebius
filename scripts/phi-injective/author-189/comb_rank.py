"""Exact comb-coordinate ranks; all outputs stay in this work folder."""
import collections, itertools, json, math, resource, signal, sys, time
sys.dont_write_bytecode = True

def words(counts):
    counts=list(counts)
    def rec(w):
        if not any(counts):
            yield tuple(w); return
        for j,c in enumerate(counts):
            if c:
                counts[j]-=1; w.append(j)
                yield from rec(w)
                w.pop(); counts[j]+=1
    return list(rec([]))

def row_poly(pair,tail):
    p={pair:1, pair[::-1]:1}
    for c in tail:
        q=collections.Counter()
        for w,v in p.items():
            q[w+(c,)]+=v
            q[(c,)+w]+=v*((-1)**(len(w)-1))
        p={w:v for w,v in q.items() if v}
    return p

def rows(mu):
    r=len(mu); ws=words(mu+(1,)); ix={w:i for i,w in enumerate(ws)}
    return ws,[{ix[v[1:]]:a for v,a in row_poly((r,w[0]),w[1:]).items() if v[0]==r} for w in ws]

def rank(rs,p):
    piv={}; chosen=[]; values=[]
    for i,row in enumerate(rs):
        v={j:a%p for j,a in row.items() if a%p}
        while v:
            j=min(v); a=v[j]
            if j not in piv:
                chosen.append(i); values.append(a)
                inv=pow(a,-1,p); piv[j]={k:b*inv%p for k,b in v.items()}
                break
            for k,b in piv[j].items():
                z=(v.get(k,0)-a*b)%p
                if z:v[k]=z
                else:v.pop(k,None)
    det=math.prod([])
    for a in values:det=det*a%p
    return len(piv),chosen,list(piv),det

def brute(mu):
    r=len(mu); ws,rs=rows(mu); n=sum(mu)+2
    def part(col,mask):
        ans=[]; b=[0]*(r+1); b[col[0]]=1
        for k,c in enumerate(col[1:]):
            if mask>>k&1:b[c]+=1
            else:ans.append(tuple(b)); b=[0]*(r+1); b[c]=1
        ans.append(tuple(b)); return tuple(sorted(ans))
    cs=[]
    for w in ws:
        col=(r,)+w
        cs.append(tuple(part(col,(1<<k)-1) for k in range(1,n-1)))
    assert len(set(cs))==len(ws)
    ci={c:i for i,c in enumerate(cs)}; actual=[{} for _ in ws]
    for j,w in enumerate(ws):
        col=(r,)+w; parts=[part(col,s) for s in range(1<<(n-1))]
        for perm in itertools.permutations(range(n-1)):
            sign=(-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
            mask=0; ch=[]
            for e in perm[:-1]:mask|=1<<e; ch.append(parts[mask])
            i=ci.get(tuple(ch))
            if i is not None:actual[i][j]=actual[i].get(j,0)+sign
    actual=[{j:a for j,a in row.items() if a} for row in actual]
    assert actual==rs,mu
    return {'mu':mu,'entries':len(ws)**2,'edge_permutations':len(ws)*math.factorial(n-1)}

def run(mu):
    signal.alarm(840); t0=time.monotonic(); ws,rs=rows(mu)
    N=len(ws); trace=0 if any(x%2 for x in mu) else (-1)**(sum(mu)//2)*math.factorial(sum(mu)//2)//math.prod(math.factorial(x//2) for x in mu)
    p=1000003; rk,ri,ci,det=rank(rs,p)
    out=dict(mu=mu,N=N,trace=trace,N_plus=(N+trace)//2,rank_mod_p=rk,prime=p,nnz=sum(map(len,rs)),minor_det_mod_p=det,seconds=time.monotonic()-t0,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    assert rk==(N+trace)//2,out
    key='_'.join(map(str,mu))
    with open('comb_certificate_'+key+'.json','w') as f:json.dump(dict(mu=mu,words=ws,rows=rs,minor_rows=ri,minor_cols=ci,result=out),f)
    print(json.dumps(out),flush=True); signal.alarm(0)
    return out

if __name__=='__main__':
    if sys.argv[1]=='validate':
        results=[brute(mu) for mu in [(1,),(2,),(3,),(4,),(1,1),(2,1),(2,2),(2,1,1)]]
        json.dump(results,open('comb_brute_validation.json','w'),indent=2);print(json.dumps(results))
    else:
        for arg in sys.argv[1:]:run(tuple(map(int,arg.split(','))))
