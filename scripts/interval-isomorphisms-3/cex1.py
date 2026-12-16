from rules import *
# u=0,v=1,p=2,q=3,w=4,t=5
x = [(2,1,1,0,0,0), (2,0,0,1,0,0), (1,1,0,0,1,0), (1,0,0,0,1,1)]   # u2vp, u2q, uvw, uwt
y = [(1,2,1,0,0,0), (0,2,0,1,0,0), (1,1,0,0,1,0), (1,0,0,0,1,1)]   # uv2p, v2q, uvw, uwt
cx, cy = canon(x), canon(y)
print('x != y up to colours:', cx != cy)
cl = closure(x)
print('closure size', len(cl), ' y reachable by R2/R3:', cy in cl)
for z in sorted(cl): print('  ', z)
