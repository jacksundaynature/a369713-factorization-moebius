from mark353 import *
from pairs import reduced
from qiso import Qd,qiso
def show(W,y):
    Rs=reals(T(W),y);A=X(W,y,Rs);P0=Ivl(W,y);assert set(P0.rk)==set(A.rk) and all(P0.lc[Z]==A.lc[Z] for Z in A.rk)
    print(W,y,"real",[tuple(c for c in R) for R in Rs],"reduced",reduced(T(y),Rs),"sumfree",not any(sum(g) in W for g in groups(Rs)),"L",A.L,"|D|",len(A.D),"interval",[len(l) for l in A.lev]);return A
pairs=[(((1,1,3),(5,)),((1,1,1,2),(2,3))),(((1,1,2),(4,)),((1,1,1,2),(2,3))),(((1,1,1,1,1,2),(2,2,3)),((2,2,2,2,4,4),(4,6,6))),
 (((1,1,3,100,100),(5,200)),((1,1,1,2,100,100),(2,3,200)))]
for a,b in pairs:
    A,B=show(*a),show(*b);print("   isomorphic intervals",next(isos(A,B,1),None) is not None,"same Q",qiso(Qd(*a),Qd(*b)))
