from vp import *
a=(1,0,0,0);b=(0,1,0,0);c=(0,0,1,0);d=(0,0,0,1)
def S(*xs):
    r=(0,0,0,0)
    for x in xs: r=vadd(r,x)
    return r
u=[b,b,S(a,b),S(a,b),c,c,S(a,c),S(a,c),d,S(a,d)]
v=[S(a,b,c)]*3+[S(a,b,d),S(a,c,d)]
print(len(interval(u,v)[0]), mu(u,v))
# (12,2): a^[6] | (a^2)^[3] | b|b ; v = a^5 b | a^7 b
A=(1,0);B=(0,1)
u=[A]*6+[(2,0)]*3+[B,B]; v=[(5,1),(7,1)]
print(mu(u,v))
