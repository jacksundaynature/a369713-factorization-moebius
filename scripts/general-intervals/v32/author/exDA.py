"""moves.md, Example 38.4: design with the common pair xy below x^4y (not expandable) in R1, and uuuv in R0.  exDA.py seed seconds A|B box"""
import sys,random,time,pickle
import numpy as np
import exBL,exBM,exBD as E,lib
from lib import *
S={'A':(['xxxxy','ubk','ucl','uhm','vgn','adi','efj'],['uuuv','xya','xbc','xde','xfg','hij','klmn']),
   'B':(['XX','XXXY','pbk','pcl','phm','pgn','qad','efi'],['pp','ppq','XYa','Xbc','Xde','Xfg','Xhi','klmn'])}
if __name__=='__main__':
    from collections import Counter
    for n,(a,b) in S.items():
        assert Counter(''.join(a))==Counter(''.join(b)),n
    seed=int(sys.argv[1]);random.seed(seed);np.random.seed(seed);n=sys.argv[3]
    f=exBL.run(*S[n],float(sys.argv[2]),int(sys.argv[4]),n,'exDA_%s.pkl'%n)
    for p,(v,W,y) in sorted(f,key=lambda t:sum(t[1][1]))[:3]: print(n,p,v,W,y)
