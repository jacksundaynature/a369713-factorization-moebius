# w_0..w_K of V_lambda using only elements of rank <= K (independent of author's code).
import sys, itertools, json
from whit import mu
def lowrank_w(lam, K):
    C=len(lam)
    blocks=[b for b in itertools.product(*[range(c+1) for c in lam]) if sum(b)>=2 and sum(b)-1<=K]
    blocks.sort()
    res=[0]*(K+1)
    def rec(start, rem, used, chosen):
        # record element
        units=[]
        for i in range(C):
            u=[0]*C; u[i]=1
            units += [tuple(u)]*(lam[i]-used[i])
        x=tuple(sorted(chosen+units))
        res[K-rem]+=mu(x)
        for j in range(start,len(blocks)):
            b=blocks[j]; e=sum(b)-1
            if e>rem: continue
            nu=[used[i]+b[i] for i in range(C)]
            if any(nu[i]>lam[i] for i in range(C)): continue
            rec(j, rem-e, nu, chosen+[b])
    rec(0,K,[0]*C,[])
    return res
if __name__=="__main__":
    # sanity vs full data
    D={tuple(json.loads(l)["shape"]):json.loads(l)["w"] for l in open("mine11.jsonl")}
    ok=all(lowrank_w(s,3)==D[s][:4] for s in D if len(D[s])>=4 and sum(s)<=9)
    print("sanity",ok)
    def lc(w): a=[abs(x) for x in w]; return [k for k in range(1,len(a)-1) if a[k]**2<a[k-1]*a[k+1]]
    for C in (3,4):
        fails=[]; n=0
        for s in itertools.combinations_with_replacement(range(6,1,-1),C):
            w=lowrank_w(s,3); n+=1
            if lc(w): fails.append((s,w))
        print(C,"colours, shapes",n,"LC fails at k<=2:",fails[:10], len(fails))
