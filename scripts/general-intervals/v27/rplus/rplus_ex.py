"""moves.md Example 32.7: interval 213 (x1000) together with the pair 2648902/3 (common class 18*31^4 overlapped by 5*18*31)"""
import pickle,time
from rplus import *
L=pickle.load(open('../../v26/moves-R/L18.pkl','rb'));a,b=L[1][2][0][0],L[1][2][1][0];k=1000;t=time.time()
A=Diag([k*v for v in a[0]]+[5,18,18,18,18,31,31,31,31,31],[k*v for v in a[1]]+[36,54,142])
B=Diag([k*v for v in b[0]]+[5,18,18,18,18,31,31,31,31,31,31],[k*v for v in b[1]]+[36,54,62,111])
print('D',len(A.D),len(B.D),'R',len(A.R),len(B.R),round(time.time()-t),flush=True)
I=isos(A,B,100);print('isos',len(I),round(time.time()-t),flush=True);st=Counter()
for x in I:
    c=classify(A,B,x);st[c['N*'],c["B'"],c['R'],rplus(A,B,x)[0]]+=1
print('(N*),(B\'),(R),(R+):',dict(st),round(time.time()-t))
