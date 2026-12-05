import sys
sys.setrecursionlimit(100000)
exec(open('red.py').read().split("bad=cnt=0")[0])
from collections import Counter
for a in (2,3,4):
    w=(6,)*a; k=6*a
    x=P(*([2]*a+[1]*(4*a)))
    I=[y for y in up(x) if w in up(y)]
    print(a,len(I), sorted(Counter(len(y) for y in I).items()))
    if a==2:
        for y in sorted(I,key=len,reverse=True): print("  ",y, mu(x,y))
