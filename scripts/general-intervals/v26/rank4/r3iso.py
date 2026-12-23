# is U(T) (T=2^4 3^2 or 3^4 4 5) isomorphic to down(Z) for Z=[{pp,p^3q^2}] resp. [{pp,p^3qr}] in a sum-free interval?
exec(open('graph_core.py').read())
def iso(A,B):
    if len(A.E)!=len(B.E): return None
    return isos(A.G,B.G,[A.rk[Z] for Z in A.E],[B.rk[Z] for Z in B.E],first=True)
cases=[([2,2,2,2,3,3],lambda p,q,r:([p]*5+[q]*2,[2*p,3*p+2*q])),([3,3,3,3,4,5],lambda p,q,r:([p]*5+[q,r],[2*p,3*p+q+r]))]
for T,mk in cases:
    U=Ivl(T,[sum(T)]);print('T',T,'|U(T)|',len(U.E),'sumfree',sumfree_reduced(T,[sum(T)]))
    for p,q,r in ((10,13,17),(10,11,23),(7,9,12),(100,113,171)):
        W,y=mk(p,q,r)
        if not sumfree_reduced(W,y): print('  W',W,'y',y,'not sum-free/reduced');continue
        Z=Ivl(W,y);R=reals(W,y);print('  W',W,'y',y,'|downZ|',len(Z.E),'realizations',len(list(R)),'iso',bool(iso(U,Z)))
