# Abstract model of lower intervals L(p,q,r) = (0hat, {(p,1),(q,1),(r,1)}) in S_{a,3}.
# Element: (t, f), t = sorted triple of red counts of the three blue blocks, f = flag (a (2,0) block present).
# S-constraint: at most one part equal to 1 (one (1,1) block).  Rank = sum(t)+f.
from itertools import permutations
def le(x,y):
    (t,f),(u,g)=x,y
    for s in set(permutations(u)):
        if all(t[i]<=s[i] for i in range(3)):
            if f==1 and g==0 and not any(s[i]-t[i]>=2 for i in range(3)): continue
            return True
    return False
def interval(top):
    p,q,r=top; a=p+q+r; T=(tuple(sorted(top)),0); out=[]
    for x in range(a+1):
        for y in range(x,a+1):
            for z in range(y,a+1):
                t=(x,y,z)
                if [x,y,z].count(1)>=2: continue
                for f in (0,1):
                    if x+y+z+2*f>a: continue
                    e=(t,f)
                    if e==((0,0,0),0) or e==T: continue
                    if le(e,T): out.append(e)
    return out
if __name__=="__main__":
    import sys
    from s2 import S_poset
    def enc(e):
        bl=sorted(v[0] for v in e if v[1]==1); f=1 if (2,0) in e else 0
        return (tuple(bl),f)
    for a in range(3,8):
        prop,less=S_poset(a,3)
        for z in prop:
            if not (len(z)==3 and all(v[1]==1 for v in z)): continue
            L=[x for x in prop if (x,z) in less]
            M=interval(tuple(sorted(v[0] for v in z)))
            okset=sorted(enc(x) for x in L)==sorted(M) and len(set(map(enc,L)))==len(L)
            okord=all(((x,y) in less)==le(enc(x),enc(y)) for x in L for y in L if x!=y)
            if not(okset and okord): print("MISMATCH",z)
    print("model3 checked a<=7")
