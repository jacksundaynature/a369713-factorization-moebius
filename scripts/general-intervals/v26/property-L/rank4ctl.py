"""controls: the known pairs violating (*) (rank 6 and 7) must be accepted as states and give 'target in F'; every L pair of the
range values<=8 with rank<=4 must be a visited type (completeness test on a sample)."""
from rank4L import *
import rank4L
def known(O,name):
    n=1+max(max(c) for R in O for c in R);C=Case(range(n),O[0])
    V=Sp(n)
    # matchings by explicit values
    val=dict(ten=[22,9,13,27,26,20,4,21,25,3],nine=[946145,494414,451731,1148297,741621,743993,991200,698938,901090])[name]
    s=lambda c:sum(val[i] for i in c)
    for R in O[1:]:
        V=V.plus([C.vec(a,b) for a,b in zip(sorted(R,key=s),sorted(O[0],key=s))])
    e=C.examine(V);print(name,"accepted",e is not None,"realizations",e and len(e[0]),"dim V",len(V.rows))
    F=Sp(n).plus(C.fibres(e[0],e[2]));print("  target in F:",F.has(C.vec((0,),(1,2))),"positive",positive(V,n))
known([[(0,1,2),(4,6,8,9),(3,5,7)],[(5,7,9),(2,4,6,8),(0,1,3)],[(2,3,6),(1,7,8,9),(0,4,5)],[(2,3,6),(1,4,5,9),(0,7,8)]],"ten")
known([[(0,1,2),(4,5,7,8),(3,6)],[(2,4,7),(0,3,6),(1,5,8)],[(6,8),(2,3,4,5),(0,1,7)],[(3,5),(1,6,7,8),(0,2,4)]],"nine")
