from rule import lower_poset
from vposet import isomorphic
def t(name,X,Y):
    P=lower_poset(X); Q=lower_poset(Y)
    print(name, P.n, Q.n, P.n==Q.n and isomorphic(P,Q), flush=True)
for k in range(1,5):
    t(f'Fa k={k} (b2)^k+ab2 vs (ab)^k+ab2',[(0,2)]*k+[(1,2)],[(1,1)]*k+[(1,2)])
for k in range(3,7):
    t(f'Fb k={k} bc^k,abc vs c2,bc^(k-1),abc',[(0,1,k),(1,1,1)],[(0,0,2),(0,1,k-1),(1,1,1)])
for k in range(3,7):
    t(f'Fc k={k} ab^k,a2b vs b2,ab^(k-1),a2b',[(1,k),(2,1)],[(0,2),(1,k-1),(2,1)])
for k in range(3,7):
    t(f'Fe k={k} ab^k vs b2,ab^(k-1)',[(1,k)],[(0,2),(1,k-1)])
for k in range(2,6):
    t(f'Fd k={k} bc^k,ac^k vs ab^k,a^k b',[(0,1,k),(1,0,k)],[(1,k),(k,1)])
