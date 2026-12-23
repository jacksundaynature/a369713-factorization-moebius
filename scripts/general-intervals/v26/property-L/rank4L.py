"""Value-free exhaustive search: is there a reduced pair with L of rank r violating (*)?
State = relation space V (rref over GF(p), p=2^61-1; all vectors have entries in -7..7, so ranks agree with ranks over Q),
containing c({w})-c(g), with R0 = {T=g+w} + rest a realization. See rank4L.md for completeness.
usage: rank4L.py rank [nopruneL]"""
import sys,random,itertools,time
from collections import Counter,defaultdict
P=(1<<61)-1
T=lambda s:tuple(sorted(s))
class Sp:
    __slots__=("d","rows")
    def __init__(s,d,rows=()): s.d=d;s.rows=dict(rows)       # pivot -> tuple
    def red(s,v):
        v=[x%P for x in v]
        for i,r in s.rows.items():
            c=v[i]
            if c: v=[(a-c*b)%P for a,b in zip(v,r)]
        return v
    def has(s,v): return not any(s.red(v))
    def plus(s,vs):
        t=Sp(s.d,s.rows)
        for v in vs:
            v=t.red(v);i=next((i for i,x in enumerate(v) if x),None)
            if i is None: continue
            iv=pow(v[i],P-2,P);v=tuple(x*iv%P for x in v)
            for k,r in list(t.rows.items()):
                if r[i]: c=r[i];t.rows[k]=tuple((a-c*b)%P for a,b in zip(r,v))
            t.rows[i]=v
        return t
    def key(s): return tuple(sorted(s.rows.items()))
    def point(s,rng):
        x=[0 if i in s.rows else rng.randrange(1,P) for i in range(s.d)]
        for i,r in s.rows.items(): x[i]=-sum(a*b for a,b in zip(r,x))%P if True else 0
        return x
def setparts(n,J):
    def rec(i,p):
        if i==n:
            if len(p)==J: yield p
            return
        if len(p)+n-i<J: return
        for j in range(len(p)): yield from rec(i+1,p[:j]+[p[j]+(i,)]+p[j+1:])
        if len(p)<J: yield from rec(i+1,p+[(i,)])
    return rec(0,[])
def fams(c):
    """families of disjoint groups (size>=2) inside the tuple c"""
    out=set()
    def rec(rem,cur):
        out.add(T(cur))
        if len(rem)<2: return
        rec(rem[1:],cur);a=rem[0]
        for k in range(1,len(rem)):
            for ix in itertools.combinations(range(1,len(rem)),k):
                rec(tuple(rem[i] for i in range(1,len(rem)) if i not in ix),cur+[(a,)+tuple(rem[i] for i in ix)])
    rec(tuple(c),[]);return out
FC={}
def famc(c):
    if c not in FC: FC[c]=list(fams(c))
    return FC[c]
class Case:
    def __init__(s,W,R0,seed=1):
        s.W=T(W);s.d=max(W)+1;s.R0=T(T(c) for c in R0);s.mult=Counter(W);s.rng=random.Random(seed)
        s.J=len(R0);s.parts=list({T(T(s.W[i] for i in c) for c in p) for p in setparts(len(W),s.J)})
    def vec(s,a,b=()):
        v=[0]*s.d
        for x in a: v[x]+=1
        for x in b: v[x]-=1
        return v
    def examine(s,V,useL=True):
        """None if some persistent obstruction is forced (exactly confirmed), else (realizations, fibre span F, fibre relations not in V, point)"""
        while True:
            x=V.point(s.rng);S=lambda g:sum(x[a] for a in g)%P
            # distinct nonzero values
            for i in range(s.d):
                if x[i]==0:
                    if V.has(s.vec((i,))): return None
                    break
                if any(x[i]==x[j] for j in range(i)):
                    j=next(j for j in range(i) if x[i]==x[j])
                    if V.has(s.vec((i,),(j,))): return None
                    break
            else: break
        y=T(S(c) for c in s.R0);real=[]
        for R in s.parts:
            if T(S(c) for c in R)==y: real.append(R)
        val={x[i]:i for i in range(s.d)}
        if useL:
            for R in real:
                for c in R:
                    if len(c)==1: s.confirm(V,R,S);return None
                    for k in range(2,len(c)+1):
                        for g in set(itertools.combinations(c,k)):
                            u=val.get(S(g))
                            if u is not None and (T(g+(u,))!=c or s.mult[u]>1):
                                s.confirm(V,R,S);assert V.has(s.vec(g,(u,)));return None
        return real,x,S
    def confirm(s,V,R,S):
        """exact check that R is a realization over V (used before every pruning by L)"""
        for a,b in zip(sorted(R,key=S),sorted(s.R0,key=S)): assert V.has(s.vec(a,b))
    def fibres(s,real,S):
        fib=defaultdict(set);cw=s.mult
        for R in real:
            for combo in itertools.product(*[famc(c) for c in R]):
                z=T(g for f in combo for g in f)
                un=cw-Counter(a for g in z for a in g)
                fib[T([S((a,)) for a in un.elements()]+[S(g) for g in z])].add(z)
        rel=[]
        for zs in fib.values():
            if len(zs)<2: continue
            by={}
            for z in zs:
                for g in z:
                    t=S(g)
                    if t in by:
                        if by[t]!=g: rel.append(s.vec(g,by[t]))
                    else: by[t]=g
        return rel
def positive(V,d):
    from scipy.optimize import linprog
    from fractions import Fraction
    A=[[ (a if a<P//2 else a-P) for a in r] for r in V.rows.values()]
    # entries may be fractions mod p: rebuild through small numerators/denominators
    def lift(a):
        a%=P
        for q in range(1,2000):
            t=a*q%P
            if t<2000: return Fraction(t,q)
            if P-t<2000: return Fraction(-(P-t),q)
        raise ValueError
    A=[[float(lift(a)) for a in r] for r in V.rows.values()]
    r=linprog([0]*d,A_eq=A,b_eq=[0]*len(A),bounds=[(1,None)]*d,method="highs") if A else None
    return r is None or r.status==0
def search(W,R0,w,g,useL=True,limit=None):
    C=Case(W,R0);V=Sp(C.d).plus([C.vec((w,),g)]);seen=set();stack=[V];st=Counter();bad=[]
    target=C.vec((w,),g)
    # differences for every partition with classes >=2 and every matching to R0
    diffs=[]
    for R in C.parts:
        if min(map(len,R))<2 or R==C.R0: continue
        for pm in set(itertools.permutations(R)):
            diffs.append([C.vec(a,b) for a,b in zip(pm,C.R0)])
    while stack:
        V=stack.pop();k=V.key()
        if k in seen: continue
        seen.add(k);e=C.examine(V,useL)
        if e is None: st['pruned']+=1;continue
        real,x,S=e;st['states']+=1;st['maxreal']=max(st['maxreal'],len(real))
        rel=C.fibres(real,S);F=Sp(C.d).plus(rel)
        if F.has(target):
            st['(*) fails']+=1;pos=positive(V,C.d);st['(*) fails, positive']+=pos
            if pos and len(bad)<3: bad.append((R0,real,len(V.rows)))
        for D in diffs:
            U=V.plus(D)
            if len(U.rows)>len(V.rows) and U.key() not in seen: stack.append(U)
        # fibre coincidences between families below the present realizations: equal content, any matching of the groups
        Dl=defaultdict(set)
        for R in real:
            for combo in itertools.product(*[famc(c) for c in R]):
                z=T(h for f in combo for h in f)
                if len(z)>1: Dl[(T(a for h in z for a in h),len(z))].add(z)
        for zs in Dl.values():
            for z,z1 in itertools.combinations(zs,2):
                for pm in set(itertools.permutations(z1)):
                    U=V.plus([C.vec(a,b) for a,b in zip(z,pm)])
                    if len(U.rows)>len(V.rows) and U.key() not in seen: stack.append(U)
        if limit and st['states']>=limit: st['LIMIT']=1;break
    return st,bad
def shapes(r):
    """(|T|, sizes of the other classes) with total rank r, |T|>=3"""
    def rest(k,mx):
        if k==0: yield ();return
        for a in range(min(k,mx),0,-1):
            for q in rest(k-a,a): yield (a+1,)+q
    for t in range(3,r+2):
        for q in rest(r-(t-1),r): yield t,q
def rgs(n):
    def rec(i,cur,m):
        if i==n: yield tuple(cur);return
        for a in range(m+1): yield from rec(i+1,cur+[a],max(m,a+1))
    return rec(0,[],0)
def cases(r):
    for t,q in shapes(r):
        n=t+sum(q);seen=set()
        for lab in rgs(n-1):
            # letter 0 = w (multiplicity one); others 1..; first t-1 positions form g
            L=[a+1 for a in lab];g=T(L[:t-1]);pos=t-1;cl=[]
            for m in q: cl.append(T(L[pos:pos+m]));pos+=m
            # canonical form under renaming: minimum over permutations of letters is avoided; use sorted signature over all renamings if few letters
            d=max(L);best=None
            if d<=7:
                for pm in itertools.permutations(range(1,d+1)):
                    f=lambda c:T(pm[a-1] for a in c)
                    k=(f(g),T(f(c) for c in cl))
                    if best is None or k<best: best=k
            if (t,q,best) in seen: continue
            seen.add((t,q,best));g2,cl2=best
            yield (t,q),(0,)+g2+tuple(a for c in cl2 for a in c),[T((0,)+g2)]+list(cl2),0,g2
if __name__=="__main__":
    r=int(sys.argv[1]);useL='nopruneL' not in sys.argv;tot=defaultdict(Counter);t0=time.time()
    for sh,W,R0,w,g in cases(r):
        st,bad=search(W,R0,w,g,useL);tot[sh]['cases']+=1
        mx=max(tot[sh]['maxreal'],st['maxreal']);tot[sh].update(st);tot[sh]['maxreal']=mx
        for b in bad: print("FAIL",sh,b,flush=True)
    for sh in tot: print("rank",r,"shape",sh,dict(tot[sh]))
    print("time",round(time.time()-t0,1))
