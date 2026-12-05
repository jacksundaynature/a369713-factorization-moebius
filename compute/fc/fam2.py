import sys, math
from ivmu import ivmu
def gen(l,m): return (-1)**(l+m-1)*math.factorial(l+m-1)//math.factorial(m)
M=int(sys.argv[1])
for core in [(1000,1000),(1000,1000,1000),(2,2),(3,3),(3,2),(4,2),(5,3,2),(2,2,2),(2,1000),(2,2,1000),(1000,1000,3100)]:
    row=[ivmu(core+(1,)*m)[0] for m in range(M+1)]
    print(core,row,"gen",[gen(len(core),m) for m in range(M+1)][:6],flush=True)
