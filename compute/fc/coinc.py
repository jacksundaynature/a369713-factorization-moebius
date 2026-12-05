import sys, math
from ivmu import ivmu
def gen(l,m): return (-1)**(l+m-1)*math.factorial(l+m-1)//math.factorial(m)
M=int(sys.argv[1])
for name,core in [("(2,L)",(2,1000)),("(3,L)",(3,1000)),("(4,L)",(4,1000)),("(2,L,L')",(2,1000,3100)),("(a,b,a+b)",(1000,3100,4100)),("(a,b,a+b,L)",(1000,3100,4100,10700))]:
    row=[]
    for m in range(0,M+1):
        v,N=ivmu(core+(1,)*m); row.append(v-gen(len(core),m))
    print(name,"mu-generic:",row,flush=True)
