# coordinator's independent census in rank four: reduced sum-free intervals, scalar values lo..hi, 5..8 blocks, from the definitions
import itertools, sys
from collections import Counter, defaultdict
def reals(W,y):
    out=set(); W=sorted(W); ys=sorted(y)
    def rec(rem, targets, acc):
        if not targets:
            if not rem: out.add(tuple(sorted(acc)))
            return
        t=targets[0]; seen=set()
        def sub(i, cur, s):
            if s==t:
                key=tuple(cur)
                if key in seen: return
                seen.add(key); r=list(rem)
                for x in cur: r.remove(x)
                rec(r, targets[1:], acc+[key]); return
            if s>t or i>=len(rem): return
            sub(i+1, cur+[rem[i]], s+rem[i])
            j=i+1
            while j<len(rem) and rem[j]==rem[i]: j+=1
            sub(j, cur, s)
        if rem: sub(0,[],0)
    rec(W, ys, []); return out
def setparts(c):
    c=list(c)
    if not c: yield []; return
    f=c[0]
    for n in range(len(c)):
        for rest in itertools.combinations(range(1,len(c)),n):
            blk=[f]+[c[i] for i in rest]; other=[c[i] for i in range(1,len(c)) if i not in rest]
            for p in setparts(other): yield [blk]+p
def elements(R):
    Z=set()
    for r in R:
        per=[set(tuple(sorted(sum(b) for b in p)) for p in setparts(c)) for c in r]
        for combo in itertools.product(*per):
            Z.add(tuple(sorted(x for t in combo for x in t)))
    return Z
def poset(W,R):
    Z=sorted(elements(R)); idx={z:i for i,z in enumerate(Z)}; n=len(W)
    up=[set() for _ in Z]
    for z in Z:
        seen=set()
        for i in range(len(z)):
            for j in range(i+1,len(z)):
                if (z[i],z[j]) in seen: continue
                seen.add((z[i],z[j]))
                w=list(z); w.pop(j); w.pop(i); w.append(z[i]+z[j]); w=tuple(sorted(w))
                if w in idx: up[idx[z]].add(idx[w])
    down=[set() for _ in Z]
    for a,s in enumerate(up):
        for b in s: down[b].add(a)
    rk=[n-len(z) for z in Z]
    return rk,up,down
def refine(rk,up,down):
    col=list(rk)
    while True:
        new=[(col[i],tuple(sorted(col[j] for j in up[i])),tuple(sorted(col[j] for j in down[i]))) for i in range(len(col))]
        m={c:k for k,c in enumerate(sorted(set(new)))}
        nc=[m[c] for c in new]
        if len(set(nc))==len(set(col)): return new  # stable: return structured colours
        col=nc
def wlkey(P):
    rk,up,down=P; col=list(rk)
    for _ in range(6):
        col=[hash((col[i],tuple(sorted(col[j] for j in up[i])),tuple(sorted(col[j] for j in down[i])))) for i in range(len(col))]
    return (len(rk),tuple(sorted(col)))
def iso(P,Q):
    rk1,up1,dn1=P; rk2,up2,dn2=Q; n=len(rk1)
    if n!=len(rk2): return False
    def cols(rk,up,dn):
        col=list(rk)
        for _ in range(6):
            col=[hash((col[i],tuple(sorted(col[j] for j in up[i])),tuple(sorted(col[j] for j in dn[i])))) for i in range(len(col))]
        return col
    c1=cols(*P); c2=cols(*Q)
    if sorted(c1)!=sorted(c2): return False
    order=sorted(range(n),key=lambda i:(rk1[i],))
    f={}; used=set()
    def bt(k):
        if k==n: return True
        a=order[k]
        for b in range(n):
            if b in used or c2[b]!=c1[a]: continue
            ok=True
            for x in dn1[a]:
                if x in f and f[x] not in dn2[b]: ok=False;break
            if ok and sum(1 for x in dn1[a] if x in f)!=len(dn1[a]): ok=False
            if ok and len(dn1[a])!=len(dn2[b]): ok=False
            if not ok: continue
            f[a]=b; used.add(b)
            if bt(k+1): return True
            del f[a]; used.discard(b)
        return False
    return bt(0)
lo,hi=int(sys.argv[1]),int(sys.argv[2]); reps=defaultdict(list); cnt=Counter(); multi=Counter(); tests=0
for n in range(5,9):
    for W in itertools.combinations_with_replacement(range(lo,hi+1),n):
        ys=set()
        for p in setparts(list(W)):
            if len(p)!=n-4 or any(len(b)<2 for b in p): continue
            ys.add(tuple(sorted(sum(b) for b in p)))
        for y in ys:
            R=reals(W,y)
            if any(len(c)<2 for r in R for c in r): continue
            M=set(g for r in R for c in r for m in range(2,len(c)+1) for g in itertools.combinations(c,m))
            if any(sum(g) in W for g in M): continue
            cnt[n]+=1
            if len(R)>1: multi[n]+=1
            P=poset(W,R); k=wlkey(P)
            for (Q,rep) in reps[k]:
                tests+=1
                if iso(P,Q): break
            else: reps[k].append((P,(W,y,len(R),n)))
    print("blocks",n,"valid intervals",cnt[n],"with several realizations",multi[n],"classes so far",sum(len(v) for v in reps.values()),flush=True)
print("TOTAL valid",sum(cnt.values()),"classes",sum(len(v) for v in reps.values()),"wl-keys",len(reps),"exact tests",tests)
