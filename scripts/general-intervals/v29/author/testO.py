"""moves.md, 34.23: census maps (all isomorphisms, cap argv[4] per pair) that are (R) [classify()] but neither single (N*) nor single (B').
usage testO.py seed part nparts   (pairs S7[part::nparts] after shuffling with seed); records how many pairs were finished."""
import pickle,time,random,sys
from combo import *
st=Counter();t0=time.time();ex=[]
S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(int(sys.argv[1])).shuffle(S7)
S7=S7[int(sys.argv[2])::int(sys.argv[3])];S7=[z for z in S7 if any(not(v==('gluing',) or v[0]==0) for v in z[2].values())][int(sys.argv[5]) if len(sys.argv)>5 else 0:];done=0;stopped=False
for _,P,res in S7:
    for k,v in res.items():
        if v==('gluing',) or v[0]==0: continue
        if time.time()-t0>55: stopped=True;break
        A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);n=0
        for a in isos(A,B,int(sys.argv[4])):
            n+=1
            X0,X1,psi=canon(A,B,a)
            if all(shape(g) for g in X0|X1) and not(hypstar(A,X0)+hypstar(B,X1)) and isform(A,B,a,X0,X1,psi): st['N*']+=1;continue
            r=classify(A,B,a);st["not N*","B'",r["B'"],'R',r['R']]+=1
            if not r["B'"]: ex.append((r['R'],)+(len(A.D),A.W,A.y,B.W,B.y,sorted(X0),sorted(X1),r.get('info')))
        done+=1;st['isos per pair','cap reached' if n>=int(sys.argv[4]) else 'complete']+=1
    if stopped: break
print('pairs finished',done,'of',sum(1 for _,P,res in S7 for k,v in res.items() if not(v==('gluing',) or v[0]==0)),'stopped',stopped)
for k,v in sorted(st.items(),key=str): print(v,k)
for e in ex: print(e)
