"""moves.md, Example 38.4: choose values from exDA_*.pkl with exactly one nontrivial fibre.  exDB.py A|B"""
import pickle,time,sys
import exBD as E,lib
from lib import *
lib.reals=lambda W,y:sorted(E.fastreals(W,y,50))
t0=time.time();n=sys.argv[1]
for p,(v,W,y) in sorted(pickle.load(open('exDA_%s.pkl'%n,'rb')),key=lambda t:sum(t[1][1])):
    if time.time()-t0>75: break
    try: P=lib.Diag(W,y)
    except NotFaithful as e: print(n,'rejected',e);continue
    nt=[len(F) for F in P.fib.values() if len(F)>1]
    print(n,'families',len(P.D),'realizations',len(P.R),'nontrivial fibres',len(nt),round(time.time()-t0,1),flush=True)
    if len(P.R)==2 and len(nt)==1:
        pickle.dump((v,P.W,P.y),open('exDB_%s.pkl'%n,'wb'));print(n,v,P.W,P.y,P.R,flush=True);break
