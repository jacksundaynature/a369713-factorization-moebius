import sys
from ivmu import ivmu
L=1000; M=int(sys.argv[1])
tests=[(3,2),(4,2),(4,3,2),(3,2,2,2),(3,3,2,2,2),(2,2),(2,2,2),(2,2,2,2),(2,2,2,2,2),(2,2,2,2,2,2),(3,3,3),(5,3,2),(4,4,2)]
for nu in tests:
    mn=min(nu); sh=tuple(v-mn+L for v in nu)
    first=None; rows=[]
    for m in range(M+1):
        if len(nu)+m>15: break
        a=ivmu(nu+(1,)*m)[0]; b=ivmu(sh+(1,)*m)[0]; rows.append((a,b))
        if a!=b and first is None: first=m
    print(nu,"first fail m=",first,rows[:first+3] if first is not None else "all equal up to m=%d"%(len(rows)-1),flush=True)
