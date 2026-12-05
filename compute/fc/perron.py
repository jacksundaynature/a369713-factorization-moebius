import sys, itertools, numpy as np
def build(a,G):
    # states: (gaps tuple, prev index or -1, flag whether descent allowed info) ; we store full relative config q (min 0) + prev
    states=[]
    for gaps in itertools.product(range(G+1),repeat=a-1):
        q=[0]
        for g in gaps: q.append(q[-1]+g)
        for prev in range(-1,a):
            states.append((tuple(q),prev))
    idx={s:i for i,s in enumerate(states)}
    N=len(states)
    A=np.zeros((N,N)); B=np.zeros((N,N))
    for (q,prev) in states:
        if prev>=0:
            Q=list(q); Q[prev]-=1
        for i in range(a):
            if i+1<a and q[i+1]==q[i]: continue
            if prev>=0 and i<prev:
                if not all(Q[t]==Q[i]+1 for t in range(i+1,prev+1)): continue
            r=list(q); r[i]+=1
            m=min(r); r2=tuple(x-m for x in r)
            if any(r2[t+1]-r2[t]>G for t in range(a-1)): continue
            # prev of moved particle: index i (sorted order preserved)
            s2=(r2,i)
            if s2 not in idx: continue
            (B if m==1 else A)[idx[s2],idx[(q,prev)]]+=1
    return states,A,B
a=int(sys.argv[1]); G=int(sys.argv[2])
states,A,B=build(a,G)
N=len(states)
M=np.linalg.solve(np.eye(N)-A,B)
w,V=np.linalg.eig(M)
k=np.argmax(abs(w)); print("a",a,"G",G,"N",N,"rho",abs(w[k]))
