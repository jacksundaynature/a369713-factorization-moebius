from core import *
cases = {'Delta':((1,3,3,3,5),(6,9)), 'C1':((1,1,1,3,3,3,5),(2,6,9)), 'C2':((1,2,5,5,5,8,12),(10,13,15)),
 'C3':((1,1,3,3,3,5,7),(6,8,9)), 'C4':((1,1,3,3,3,3,5),(4,6,9)), 'C5':((1,3,3,3,3,3,5),(6,6,9))}
for k,(W,y) in cases.items():
    A=Pres(W,y); assert A.ok
    mA=marks(A)
    isos=list(isomorphisms(A,A))
    nl=sum(1 for b in isos if lift(A,A,b) is not None)
    nm=sum(1 for b in isos if preserves_marks(A,A,b,mA,mA))
    bad=sum(1 for b in isos if (lift(A,A,b) is not None)!=preserves_marks(A,A,b,mA,mA))
    print(k,'|P|',len(A.P),'|D|',len(A.D),'rho',len(A.reals),'aut',len(isos),'lift',nl,'markpres',nm,'mismatch',bad,'marks',len(mA))
