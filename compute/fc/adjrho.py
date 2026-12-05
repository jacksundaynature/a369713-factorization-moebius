import sys, itertools, numpy as np
def rho(a,G=2,spread=None,iters=3000):
    states=[]
    for gaps in itertools.product(range(G+1),repeat=a-1):
        q=[0]
        for g in gaps: q.append(q[-1]+g)
        if spread is not None and q[-1]>spread: continue
        for prev in range(-1,a): states.append((tuple(q),prev))
    idx={s:i for i,s in enumerate(states)}; N=len(states)
    src=[];dst=[]
    for (q,prev) in states:
        if prev>=0:
            Q=list(q); Q[prev]-=1
        for i in range(a):
            if i+1<a and q[i+1]==q[i]: continue
            if prev>=0 and i<prev:
                if not all(Q[t]==Q[i]+1 for t in range(i+1,prev+1)): continue
            r=list(q); r[i]+=1; m=min(r); r2=tuple(x-m for x in r)
            s2=(r2,i)
            if s2 in idx: src.append(idx[(q,prev)]); dst.append(idx[s2])
    src=np.array(src); dst=np.array(dst)
    v=np.ones(N); lam=0
    for it in range(iters):
        w=np.zeros(N); np.add.at(w,dst,v[src])
        # average two steps to handle periodicity
        nrm=w.max()
        if nrm==0: return 0,N
        lam_new=nrm/v.max(); v=w/nrm
        lam=lam_new
    # better estimate: ratio of sums over 2 steps
    w=np.zeros(N); np.add.at(w,dst,v[src]); w2=np.zeros(N); np.add.at(w2,dst,w[src])
    return (w2.sum()/v.sum())**0.5, N
for a in range(2,int(sys.argv[1])+1):
    r,N=rho(a,2,a); print(a,N,round(r,4),flush=True)
