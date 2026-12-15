from vp import *
def size(W): return sum(len(L) for L in upper_set(W))
# C={2,2,2,1} in (7): coords a,x,y ; W* coords g,a,x,y
W=[(2,0,0)]*3+[(1,1,0),(0,1,0),(0,0,1),(0,0,1)]
Ws=[(1,0,0,0)]*3+[(0,1,1,0),(0,0,1,0),(0,0,0,1),(0,0,0,1)]
print(size(W),size(Ws))
# fully isolated via D-parts: (4): a^2 | a+x | a+x | y | y
W=[(2,0,0),(1,1,0),(1,1,0),(0,0,1),(0,0,1)]
Ws=[(1,0,0,0),(0,1,1,0),(0,1,1,0),(0,0,0,1),(0,0,0,1)]
print(size(W),size(Ws))
# negative control: a^2 | a+x | a | x  (2 = 1+1 with x balancing) -> not isolated
W=[(2,0),(1,1),(1,0),(0,1)]; Ws=[(1,0,0),(0,1,1),(0,1,0),(0,0,1)]
print(size(W),size(Ws))
