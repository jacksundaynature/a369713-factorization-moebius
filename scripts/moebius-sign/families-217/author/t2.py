from vp import *
# coords: a,x,y,z
W=[(4,1,0,0),(2,0,0,0),(1,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,1)]
# W' coords: g4,g2,g1,x,y,z
Wp=[(1,0,0,1,0,0),(0,1,0,0,0,0),(0,0,1,0,1,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1),(0,0,0,0,0,1)]
print(sum(len(L) for L in upper_set(W)), sum(len(L) for L in upper_set(Wp)))
# non-dissociated: a,a,a^2 ...
W=[(1,1,0,0),(1,0,0,0),(2,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,1)]
Wp=[(0,1,1,0,0),(0,1,0,0,0),(1,0,0,1,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1),(0,0,0,0,1)]
print(sum(len(L) for L in upper_set(W)), sum(len(L) for L in upper_set(Wp)))
m=mobius_upper(W); Wn=norm(W)
print(all(sign_ok(Wn,z,x) for z,x in m.items()))
