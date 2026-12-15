# Test conjectures 1,2 on (core,1^k) for 2-colour cores up to mass 17, via Theorem A (proved)
import json, glob, itertools
from math import factorial
D={}
for f in glob.glob("../../codex/REQ-191/posets*.jsonl"):
    for l in open(f):
        r=json.loads(l)
        if "whitney_rank" in r: D[tuple(r["shape"])]=r["whitney_rank"]
for l in open("mine11.jsonl"):
    r=json.loads(l); D.setdefault(tuple(r["shape"]),r["w"])
def W(lam):
    key=tuple(sorted((c for c in lam if c>0),reverse=True))
    if not key: return [1]
    if key in D: return D[key]
    if len(key)==1: n=key[0]; return [1,-1]+[0]*(n-2) if n>1 else [1]
    raise KeyError(key)
memo={}
def Wext(lam,k):  # w of (lam,1^k), Theorem A recursively
    key=(tuple(lam),k)
    if key in memo: return memo[key]
    if k==0: return W(lam)
    # (lam,1^k) = ((lam,1^{k-1}),1): sum over b <= (lam,1^{k-1})
    n=sum(lam)+k
    P={}
    for b in itertools.product(*[range(c+1) for c in lam]):
        for j in range(k):  # number of the k-1 simple colours absorbed
            from math import comb
            t=sum(b)+j; m=factorial(t)
            for x in b: m//=factorial(x)
            m*=comb(k-1,j)
            sub=Wext(tuple(c-x for c,x in zip(lam,b)),k-1-j)
            ns=n-1-t
            for i,c in enumerate(sub):  # P_sub has t^{ns - i}
                e=ns-i+1
                P[e]=P.get(e,0)+(-1)**t*m*c
    w=[P.get(n-i,0) for i in range(n)]
    memo[key]=w; return w
def lcfail(w):
    a=[abs(x) for x in w]; return [i for i in range(1,len(a)-1) if a[i]**2<a[i-1]*a[i+1]]
print("check vs direct:",Wext((7,6),0)==D[(7,6)], Wext((3,2),1)==D[(3,2,1)], Wext((2,2),2)==D[(2,2,1,1)], Wext((4,3),2)==D[(4,3,1,1)])
cores=[s for s in D if len(s)==2 and s[1]>=2 and sum(s)>=13]
for s in sorted(cores,key=sum):
    w0=D[s]; signbad0=[i for i,c in enumerate(w0) if (-1)**i*c<0]
    for k in range(1,4):
        try: w=Wext(s,k)
        except KeyError as e: print(s,k,"missing",e); break
        sb=[i for i,c in enumerate(w) if (-1)**i*c<0]
        if signbad0 or sb or lcfail(w): print(s,"core signbad",signbad0,"k",k,"signbad",sb,"LCfail",lcfail(w))
print("done", len(cores),"cores")
