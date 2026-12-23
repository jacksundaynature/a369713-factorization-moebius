# sample rank-7 types (out7: all types with an unprotected Delta element; read only), integer representatives as in graph/cat.py
# output: samp7.txt lines  th|W|y|ncand   (ncand = number of (c,x,e) with c^3xe in W, x+e=2c, 2c,3c in y)
import random,sys,os
from fractions import Fraction
from collections import Counter
exec(open('core.py').read())
def rref(rows,d):
    if not rows: return [],[],list(range(d))
    A=[[Fraction(x) for x in r] for r in rows];piv=[];r=0
    for c in range(d):
        p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r];A[r]=[x/A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0: A[i]=[a-A[i][c]*b for a,b in zip(A[i],A[r])]
        piv.append(c);r+=1
    return A,piv,[c for c in range(d) if c not in piv]
B='out7/'
N=int(sys.argv[1]);rng=random.Random(int(sys.argv[2]))
sz=os.path.getsize(B+'types.txt');f=open(B+'types.txt','rb');picks=[]
while len(picks)<N:
    f.seek(rng.randrange(sz));f.readline();l=f.readline().decode().strip()
    if l: picks.append(l.split('|'))
byf={}
for a in picks:
    fn,ln=a[7].split(':');byf.setdefault(fn,{})[int(ln)]=a
def cands(W,y):
    cW=Counter(W);sy=set(y);n=0
    for c in cW:
        if cW[c]<3 or 2*c not in sy or 3*c not in sy: continue
        for x in cW:
            e=2*c-x
            if x<e and e in cW and x!=c: n+=1
    return n
out=open(sys.argv[3],'w')
for fn,d in byf.items():
    want=set(d);got={}
    with open(B+'states/%s.txt'%fn) as g:
        for i,l in enumerate(g,1):
            if i in want: got[i]=l
            if len(got)==len(want): break
    for ln,a in d.items():
        st=got[ln].split('|');m=list(map(int,st[0].split()));dd=len(m)
        rel=[list(map(int,x.split())) for x in st[1].split(';') if x.strip()];gs=list(map(int,st[2].split()))
        A,piv,free=rref(rel,dd);nI,nR=int(a[4]),int(a[6])
        for tr in range(30000):
            K=8+tr//300;v=[0]*dd
            for fr in free: v[fr]=Fraction(rng.randint(1,K))
            for i,c in enumerate(piv): v[c]=-sum(A[i][fr]*v[fr] for fr in free)
            if any(x.denominator!=1 for x in v): continue
            v=[int(x) for x in v]
            if min(v)<1 or len(set(v))<dd: continue
            W=sorted(v[c] for c in range(dd) for _ in range(m[c]));y=sorted(sum(v[c]*((g>>(4*c))&15) for c in range(dd)) for g in gs)
            R=sumfree_reduced(W,y)
            if not R or len(R)!=nR: continue
            if len(Ivl(W,y).E)!=nI: continue
            out.write('%s|%s|%s|%d\n'%(a[1],','.join(map(str,W)),','.join(map(str,y)),cands(W,y)));out.flush();break
        else: print('no rep',a[1],file=sys.stderr)
