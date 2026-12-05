import sys
sys.setrecursionlimit(100000)
exec(open('iv.py').read().split("print(mu(P(2,2,1,1,1,1)")[0])
def muN(nu,w):
    k=sum(w); m=k-sum(nu)
    if m<0: return 0
    return mu(P(*(list(nu)+[1]*m)),P(*w))
def packs(nu,w):
    nu=sorted(nu,reverse=True)
    def rec(i,b):
        if i==len(nu): return True
        seen=set()
        for j in range(len(b)):
            if b[j]>=nu[i] and b[j] not in seen:
                seen.add(b[j]); bb=list(b); bb[j]-=nu[i]
                if rec(i+1,bb): return True
        return False
    return rec(0,list(w))
bad=cnt=0
for k in range(4,15):
    for w in parts(k):
        if 1 in w: continue
        for a in range(1,k//2):
            if not packs([2]*(a+1),w) or w==P(*([2]*(a+1))): continue
            lhs=muN((2,)*a,w)
            rhs=0
            for s in range(2*a,k+1):
                for nu in parts(s):
                    if 1 in nu or nu==tuple([2]*a): continue
                    if sum(x//2 for x in nu)!=a: continue
                    if packs(nu,w): rhs-=muN(nu,w)
            cnt+=1
            if lhs!=rhs: bad+=1; print("fail",a,w,lhs,rhs)
print("checked",cnt,"bad",bad)
