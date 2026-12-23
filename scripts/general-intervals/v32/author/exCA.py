"""A smaller design than that of Example 37.3 of moves.md (not used in the paper).  A: R1={uuuv,xab,xcd,xef,xghi,jkl}, R0={xxxxu,uva,ubc,dgj,ehk,fil} (|W|=20, y=u in x^4y).
B: R1={pp,ppq,Xab,Xcd,Xef,Xgh,Xijk}, R0={XX,XXXp,pqa,pkc,pbe,idg,jfh} (|W|=21, Y=p).   exCA.py seed seconds A|B box"""
import sys,random,numpy as np,warnings
warnings.filterwarnings('ignore')
import exBL
S={'A':(['uuuv','xab','xcd','xef','xghi','jkl'],['xxxxu','uva','ubc','dgj','ehk','fil']),
   'B':(['pp','ppq','Xab','Xcd','Xef','Xgh','Xijk'],['XX','XXXp','pqa','pkc','pbe','idg','jfh'])}
seed=int(sys.argv[1]);random.seed(seed);np.random.seed(seed);n=sys.argv[3]
f=exBL.run(*S[n],float(sys.argv[2]),int(sys.argv[4]),n,'exCA_%s.pkl'%n)
for p,(v,W,y) in sorted(f,key=lambda t:sum(t[1][1]))[:2]: print(n,p,v,W,y)
