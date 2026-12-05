# exact mu(x,(k)) on the interval [x,(k)] in P_k, by bitset upper sets
import numpy as np
def ivmu(x):
    x=tuple(sorted(x,reverse=True))
    idx={x:0}; E=[x]; lev=[x]
    while lev:
        nxt=[]
        for y in lev:
            for i in range(len(y)):
                for j in range(i+1,len(y)):
                    if j>i+1 and y[j]==y[j-1]: continue
                    z=list(y); a=z[i]+z[j]; del z[j]; del z[i]; z.append(a); z=tuple(sorted(z,reverse=True))
                    if z not in idx: idx[z]=len(E); E.append(z); nxt.append(z)
        lev=nxt
    N=len(E)
    E.sort(key=len); idx={e:i for i,e in enumerate(E)}  # fewer parts first (top first)
    up=[None]*N; mu=np.zeros(N,dtype=object)
    for t,y in enumerate(E):
        u=np.zeros(N,dtype=bool)
        for i in range(len(y)):
            for j in range(i+1,len(y)):
                z=list(y); a=z[i]+z[j]; del z[j]; del z[i]; z.append(a); z=tuple(sorted(z,reverse=True))
                w=idx[z]; u|=up[w]; u[w]=True
        up[t]=u
        mu[t]=1 if len(y)==1 else -mu[u].sum()
    return int(mu[idx[x]]),N
if __name__=="__main__":
    print(ivmu((2,2,1,1)), ivmu((3,7,15,1,1)))
