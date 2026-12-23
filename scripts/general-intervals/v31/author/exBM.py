"""moves.md, Example 37.3: choose values from exBL_*.pkl with only one nontrivial fibre, and check the map A->B.
Fibres are counted without Diag: families below R1 and below R0, equality of values."""
import pickle,time,sys
import exBD as E, lib
from lib import *
from itertools import combinations
t0=time.time()
lib.reals=lambda W,y:sorted(E.fastreals(W,y,50))       # complete: all subsets of W for every sum
def pick(n,lim):
    for p,(v,W,y) in sorted(pickle.load(open('exBL_%s.pkl'%n,'rb')),key=lambda t:sum(t[1][1])):
        if time.time()-t0>lim: break
        try: P=lib.Diag(W,y)
        except NotFaithful as e: print(n,'rejected',e);continue
        nt=[len(F) for F in P.fib.values() if len(F)>1]
        print(n,'families',len(P.D),'realizations',len(P.R),'nontrivial fibres',len(nt),round(time.time()-t0,1),flush=True)
        if len(P.R)==2 and len(nt)==1:
            pickle.dump((v,P.W,P.y),open('exBM_%s.pkl'%n,'wb'));print(n,v,P.W,P.y,P.R,flush=True);return
if __name__=='__main__': pick(sys.argv[1],100)
