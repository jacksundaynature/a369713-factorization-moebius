"""moves.md, Example 37.2: g=uuuv in X, not in every realization.  Values for A, then the map A->B given by the shapes, checked from the definitions.  exBG.py seed seconds"""
import sys,time,random,pickle
import numpy as np
import exBD as E
from crit import *
seed=int(sys.argv[1]);random.seed(seed);np.random.seed(seed);t0=time.time()
b=None
for box in (40,60,100,400):
    r=E.search(['pp','ppq','Xab','Xzc','Xfh','Yek'],['pqzk','pae','pbf','pch','XX','XY'],10,'B box %d'%box,box)
    if r: b=r[0];break
a=None
for box in (15,25,40,100,200):
    for S in (['xab','xec','yzd','kfh'],['xab','xzc','yed','kfh'],['xab','xzc','xfh'][:2]+['yed','kfh']):
        if a is None and time.time()-t0<float(sys.argv[2]):
            r=E.search(['uuuv']+S,['uvzk','uae','ubf','cdh','xxy'],8,'A box %d'%box,box)
            if r: a=r[0]
pickle.dump([(q[0],q[1].W,q[1].y) if q else None for q in (a,b)],open('exBG.pkl','wb'))
for n,q in (('A',a),('B',b)):
    if q: print(n,q[0],q[1].W,q[1].y,len(q[1].D),q[1].R)
