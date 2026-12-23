"""moves.md, 35.16, item 6: every comparison of the rank-seven census, identified by (record, key): is the pair joined by a single (N*), a single (B'), or a move (R)?
All isomorphisms (cap CAP, flagged), all admissible* X,X' of all four shapes (Theorem 35.5).  testAA.py part nparts start -> appends to AA_part.jsonl; resumes by identifier"""
import pickle,time,sys,json,os
from crit import *
from testP import adm
part,n=int(sys.argv[1]),int(sys.argv[2]);CAP=200;LIM=float(sys.argv[3]) if len(sys.argv)>3 else 55
S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));t0=time.time()
J=[(i,str(k),P_[k[0]],P_[k[1]]) for i,(_,P_,res) in enumerate(S7) for k,v in res.items() if not(v==('gluing',) or v[0]==0)]
fn=f'AA_{part}.jsonl';done=set()
if os.path.exists(fn): done={(d['rec'],d['key']) for d in map(json.loads,open(fn))}
out=open(fn,'a')
for j,(i,k,p,q) in enumerate(J):
    if j%n!=part or (i,k) in done: continue
    if time.time()-t0>LIM: break
    A,B=Diag(*p),Diag(*q);L=isos(A,B,CAP);e=frozenset();S0,S1=Sys(A,e),Sys(B,e);c=Counter();XA=None
    for a in L:
        X,Y,psi=canon(A,B,a)
        ns=all(shape(g) for g in X|Y) and not(hypstar(A,X)+hypstar(B,Y));bp=crit(S0,S1,a)[0]
        r='N*&B' if ns and bp else 'N*' if ns else 'B' if bp else None
        if r is None:
            if XA is None:
                XA=adm(A)[1];XB=adm(B)[1];SA={x:Sys(A,x) for x in XA};SB={y:Sys(B,y) for y in XB}
            r='R only' if any(crit(SA[x],SB[y],{SA[x].e[f]:SB[y].e[a[f]] for f in A.D})[0] for x in XA for y in XB) else 'none'
        c[r]+=1
    out.write(json.dumps({'rec':i,'key':k,'isos':len(L),'cap':len(L)>=CAP,'c':dict(c),'W':[p,q],'fam':len(A.D)})+'\n');out.flush()
print('jobs',len(J),'time',round(time.time()-t0,1))
