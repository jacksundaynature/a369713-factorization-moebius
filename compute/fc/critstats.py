import sys, collections
exec(open('critinc.py').read().split("top=(K,)")[0])
mode=sys.argv[3] if len(sys.argv)>3 else 'base'
def merged(y,z):
    rem=sorted((Counter(y)-Counter(z)).elements())
    if len(rem)==1: rem=rem*2
    return tuple(rem)
if mode=='pairmin': label=lambda y,z:(-created(y,z),merged(y,z)[0],z)
if mode=='pairmaxneg': label=lambda y,z:(-created(y,z),-merged(y,z)[0],z)
top=(K,)
tot=0; viol=0; maxinv=0; maxdesc=0; desc_kinds=collections.Counter()
for x in parts(K):
    if len(x)<3 or len(x)>maxb: continue
    ch=bh.maximal_chains(x,top,covers,label)
    n=len(ch[0])-1; interior=list(range(1,n)); earlier=[]
    for C in ch:
        skipped=[]
        for a in interior:
            for b in range(a,n):
                rest=set(C[:a])|set(C[b+1:])
                if any(rest<=E for E in earlier): skipped.append((a,b))
        msi=[I for I in skipped if not any(J!=I and J[0]>=I[0] and J[1]<=I[1] for J in skipped)]
        J=[]; cur=sorted(msi); cov=set()
        while cur:
            cur.sort(); f=cur[0]; J.append(f); cov|=set(range(f[0],f[1]+1))
            new=[(max(I[0],f[1]+1),I[1]) for I in cur[1:] if max(I[0],f[1]+1)<=I[1]]
            cur=[I for I in set(new) if not any(K2!=I and K2[0]>=I[0] and K2[1]<=I[1] for K2 in new)]
        if cov==set(interior):
            tot+=1
            s=[created(C[i],C[i+1]) for i in range(n)]
            inv=sum(1 for i in range(n) for j in range(i+1,n) if s[i]>s[j])
            d=sum(1 for i in range(n-1) if s[i+1]<s[i])
            maxinv=max(maxinv,inv); maxdesc=max(maxdesc,d)
            if inv: viol+=1
            for i in range(n-1):
                if s[i+1]<s[i]:
                    m1=merged(C[i],C[i+1]); m2=merged(C[i+1],C[i+2])
                    nested = (s[i] in m2)
                    desc_kinds['nested' if nested else 'disjoint']+=1
        earlier.append(set(C))
print(K,mode,"critical",tot,"non-monotone",viol,"max inversions",maxinv,"max descents",maxdesc,dict(desc_kinds))
