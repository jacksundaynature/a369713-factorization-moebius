"""Reconstruction of the unsaved inline run (import inside the loop).  moves.md, 36.15, item 8: plain search for failures of (C3) under (C1),(C2), g=uuuv.  A similar search was first run inline and not saved; see testAP0.py.   testAP0.py > testAP0.log"""
import sys
sys.argv=['x','1','0']
import random
from crit import *
from repl2 import separated
from testAK import mkD
def T_(x): return tuple(sorted(x))
random.seed(5);n=bad=0;best=None;pres=0
for _ in range(60000):
    u,v=random.sample(range(1,14),2);cl=[[u,u,u,v]]
    s=random.choice((2*u,2*u+v));p=random.randint(1,s-1);q=s-p
    cl+=[[p]+[random.randint(1,20) for _ in range(random.randint(1,2))],[q]+[random.randint(1,20) for _ in range(random.randint(1,2))]]
    W=sum(cl,[]);A=mkD(W,[sum(c) for c in cl],300)
    if A is None: continue
    pres+=1;g=T_((u,u,u,v))
    from testAM import cands,kind          # first import here reseeds random with 1, as in the unsaved inline run
    for h,a,b in cands(A):
        if h!=g or kind(A,g,u,v)!='none': continue
        n+=1
        if not separated(A,g,u,v,3):
            bad+=1;k=(sum(W),A.W,A.y,A.R)
            if best is None or k<best: best=k
print('trials 60000, presentations',pres,'C1,C2 hold',n,'C3 fails',bad,'smallest',best)
