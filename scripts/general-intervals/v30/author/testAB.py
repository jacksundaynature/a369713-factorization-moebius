"""Check for testAA.py: for every listed census map with admissible* canonical sets, does the formula of a move (N*) hold (isform)?  testAB.py part nparts seconds; resumes by identifier"""
import pickle,time,sys,json,os
from crit import *
from moveN import *
part,n,LIM=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));t0=time.time()
J=[(i,str(k),P_[k[0]],P_[k[1]]) for i,(_,P_,res) in enumerate(S7) for k,v in res.items() if not(v==('gluing',) or v[0]==0)]
fn=f'AB_{part}.jsonl';done=set()
if os.path.exists(fn): done={(d['rec'],d['key']) for d in map(json.loads,open(fn))}
out=open(fn,'a')
for j,(i,k,p,q) in enumerate(J):
    if j%n!=part or (i,k) in done: continue
    if time.time()-t0>LIM: break
    A,B=Diag(*p),Diag(*q);c=Counter()
    for a in isos(A,B,200):
        X,Y,psi=canon(A,B,a)
        ns=all(shape(g) for g in X|Y) and not(hypstar(A,X)+hypstar(B,Y))
        c['other' if not ns else 'ok' if isform(A,B,a,X,Y,psi) else 'BAD']+=1
    out.write(json.dumps({'rec':i,'key':k,'c':dict(c)})+'\n');out.flush()
