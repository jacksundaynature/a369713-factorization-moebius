from graph195 import *

def double(m):
    start=time.monotonic()
    pp=[tuple(sorted(tuple(int(i in set(bits(B))) for i in range(m)) for B in pi)) for pi in setparts(m)]
    states={tuple(sorted(a+b)) for a in pp for b in pp}
    P=Poset.__new__(Poset);P.shape=(2,)*m;P.p=sorted(states,key=lambda p:(-len(p),p));P.n=len(P.p)
    P.idx={p:i for i,p in enumerate(P.p)};P.up=[0]*P.n;P.down=[0]*P.n
    for i in range(P.n-1,-1,-1):
        u=0
        for q in merged(P.p[i]):
            if q in P.idx:
                j=P.idx[q];u|=(1<<j)|P.up[j]
        P.up[i]=u
        for j in bits(u):P.down[j]|=1<<i
    P.adj=[P.up[i]|P.down[i]|(1<<i) for i in range(P.n)]
    mu=[1]
    for i in range(1,P.n):mu.append(-sum(mu[j] for j in bits(P.down[i])))
    count={i:1 for i in range(1,P.n-1)};fs=[]
    while count:
        fs.append(sum(count.values()));nxt={}
        for i,a in count.items():
            for j in bits(P.up[i]&~(1<<(P.n-1))):nxt[j]=nxt.get(j,0)+a
        count=nxt
    assert -1+sum((-1)**i*a for i,a in enumerate(fs))==mu[-1]
    out={'m':m,'elements':P.n,'mobius':mu[-1],'raw_faces':fs,'raw_cells':sum(fs),'seconds':time.monotonic()-start,
         'rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    if m<=4:
        h=homology(P,P.up[0]&P.down[-1]);out['homology']=h
        assert h['euler']==mu[-1]
    (ROOT/('double'+str(m)+'.json')).write_text(json.dumps(out,indent=2));print(json.dumps(out),flush=True)

if __name__=='__main__':
    for m in map(int,sys.argv[1:]):double(m)
