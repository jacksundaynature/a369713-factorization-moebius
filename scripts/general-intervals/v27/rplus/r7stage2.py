"""Stage 2 for the whole rank-seven list (moves.md Remark 32.8): for every set of types with two or more local-gluing classes
(SPLIT lines of ../census/*.out), faithful integer forms, all diagram isomorphisms between class representatives, and the tests
(N*), (B'), (R) of combo.py.  usage: r7stage2.py seconds [cap]; results are appended to ../census/stage2.pkl (one entry per set), sets already done are skipped"""
import sys,glob,pickle,time
from collections import Counter
from strict import integer
from lib import *; from combo import *
from runpairs import colored
import os
SEC=float(sys.argv[1]);CAP=int(sys.argv[2]) if len(sys.argv)>2 else 3000;T0=time.time()
OUT='../census/stage2.pkl';done=pickle.load(open(OUT,'rb')) if os.path.exists(OUT) else []
seen={d[0] for d in done}
groups=[]
for f in sorted(glob.glob('../census/c_*.out')):
    for l in open(f):
        if l.startswith('SPLIT'): groups.append(tuple(int(t.split(':')[1]) for t in l.split()[1:]))
groups=sorted(set(groups));mine=[g for g in groups if g not in seen];need={n for g in mine for n in g};st={}
with open('inputs/rank7_reps.txt') as fh:
    for i,l in enumerate(fh,1):
        if i in need: st[i]=l
out=done
for g in mine:
    if time.time()-T0>SEC: break
    t0=time.time();P={n:Diag(*integer(st[n],7)) for n in g};res={}
    for i in range(len(g)):
        for j in range(i+1,len(g)):
            A,B=P[g[i]],P[g[j]];glu=len(isos(colored(A),colored(B),1));c=Counter();full=False
            if glu: res[g[i],g[j]]=('gluing',);continue
            for lim in (10,CAP):
                I=isos(A,B,lim);c=Counter();full=len(I)<lim
                for a in I:
                    r=classify(A,B,a);c[('N*' if r['N*'] else '-')+(" B'" if r["B'"] else ' -')+(' R' if r['R'] else ' -')]+=1
                if any(k[:2]=='N*' or "B'" in k for k in c): break
            res[g[i],g[j]]=(len(I),full,dict(c))
    com=[len(set.intersection(*[set(R) for R in P[n].R])) for n in g]
    print(g,'I',len(P[g[0]].fib),'R',[len(P[n].R) for n in g],'common',com,res,round(time.time()-t0),flush=True)
    out.append((g,{n:(P[n].W,P[n].y) for n in g},res))
    pickle.dump(out,open(OUT,'wb'))
print('done',len(out),'of',len(groups),'sets known so far')
