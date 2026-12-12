# The support poset S_{a,b} for b=2,3: elements of V_{a,b} whose non-singleton blocks are: no pure block of size>=3,
# each atom (2,0),(1,1),(0,2) at most once.  Order induced from V (merging).
import sys
from vposet import le, norm, vparts
def in_S(e):
    ns=[v for v in e if v[0]+v[1]>=2]
    if any((v[0]==0 or v[1]==0) and v[0]+v[1]>=3 for v in ns): return False
    for z in [(2,0),(1,1),(0,2)]:
        if ns.count(z)>=2: return False
    return True
def S_poset(a,b):
    els=[e for e in vparts(a,b) if in_S(e)]
    bot=norm([(1,0)]*a+[(0,1)]*b); top=((a,b),)
    prop=[e for e in els if e not in (bot,top)]
    less={(x,y) for x in prop for y in prop if x!=y and len(x)>len(y) and le(x,y)}
    return prop, less
def short(e): return tuple(v for v in e if v[0]+v[1]>=2)
if __name__=="__main__":
    a,b=int(sys.argv[1]),int(sys.argv[2])
    prop,less=S_poset(a,b)
    print(len(prop),"elements")
    for e in sorted(prop,key=lambda e:-len(e)): print(len(e),short(e),"covers:",[short(y) for y in prop if (e,y) in less and not any((e,z) in less and (z,y) in less for z in prop)])
