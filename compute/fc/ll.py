import sys
from ivmu import ivmu
core=tuple(int(a) for a in sys.argv[2].split(','))
r=[abs(ivmu(core+(1,)*m)[0]) for m in range(int(sys.argv[1])+1)]
print(core,r)
# guess: (1-x)a = 1 + x^2(1+x)/(1-x^2-x^4)
import itertools
N=len(r); F=[0]*N
g=[0]*N; 
# series of x^2(1+x)/(1-x^2-x^4)
s=[0]*N
for n in range(N):
    s[n]=(1 if n in(2,3) else 0)+(s[n-2] if n>=2 else 0)+(s[n-4] if n>=4 else 0)
a=[0]*N; acc=0
for n in range(N): acc+=(1 if n==0 else 0)+s[n]; a[n]=acc
print("guess",a)
