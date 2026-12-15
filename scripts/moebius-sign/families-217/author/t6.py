from vp import *
from t4 import free_pair_data
W=[(1,0)]*6+[(2,0)]*3+[(0,1),(0,1)]; v=[(5,1),(7,1)]
m0,A,Cc,r,mt=free_pair_data(W,v)
print('mu',m0,'rank',r)
for z,x in A.items(): print(' A',z,x)
for z,x in Cc.items(): print(' C',z,x)
