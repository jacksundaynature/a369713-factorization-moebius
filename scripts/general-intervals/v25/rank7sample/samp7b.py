# samp7b.py part seed N out : random types of out7/types.txt (read only), states read in one pass per file; keep those with >=2 candidate Delta cores;
# representative = scaled generic positive solution; checked by number of realizations and interval size
import random,sys,os,csv,time
from fractions import Fraction
from math import lcm
exec(open('sobs.py').read());exec(open('fast.py').read())
src=open('samp7.py').read();exec(src[src.index('def rref'):src.index("B='")]);exec(src[src.index('def cands'):src.index('out=open')])
B='out7/'
rng=random.Random(int(sys.argv[1]));N=int(sys.argv[2]);bud=float(sys.argv[4]);T0=time.time()
sz=os.path.getsize(B+'types.txt');f=open(B+'types.txt','rb');byf={}
for _ in range(N):
    f.seek(rng.randrange(sz));f.readline();l=f.readline().decode().strip()
    if l: a=l.split('|');fn,ln=a[7].split(':');byf.setdefault(fn,{})[int(ln)]=a
items=[]
for fn,d in byf.items():
    with open(B+'states/%s.txt'%fn) as g:
        for i,l in enumerate(g,1):
            if i in d: items.append((d[i],l))
rng.shuffle(items);print('states read',len(items),'%.0fs'%(time.time()-T0),file=sys.stderr)
out=open(sys.argv[3],'w');n=norep=few=0
for a,l in items:
    if time.time()-T0>bud: break
    st=l.split('|');m=list(map(int,st[0].split()));dd=len(m);n+=1
    rel=[list(map(int,x.split())) for x in st[1].split(';') if x.strip()];gs=list(map(int,st[2].split()))
    A,piv,free=rref(rel,dd);ok=False;hit=0
    for tr in range(3000):
        K=20+tr//10;v=[Fraction(0)]*dd
        for fr in free: v[fr]=Fraction(rng.randint(1,K))
        for i,c in enumerate(piv): v[c]=-sum(A[i][fr]*v[fr] for fr in free)
        if min(v)<=0 or len(set(v))<dd: continue
        q=lcm(*[x.denominator for x in v]);v=[int(x*q) for x in v]
        W=sorted(v[c] for c in range(dd) for _ in range(m[c]));y=sorted(sum(v[c]*((g>>(4*c))&15) for c in range(dd)) for g in gs)
        if cands(W,y)<2: few+=1;ok=True;break
        R=sumfree_reduced(W,y);hit+=1
        if hit>40: break
        if not R or len(R)!=int(a[6]) or len(Ivl(W,y).E)!=int(a[4]): continue
        out.write('%s|%s|%s\n'%(a[1],','.join(map(str,W)),','.join(map(str,y))));ok=True;break
    norep+=not ok
print('tried',n,'cands<2',few,'norep',norep,file=sys.stderr)
