import sys
from binrec import M
v=int(sys.argv[1]); A=int(sys.argv[2])
prev=None
for a in range(1,A+1):
    m=M((2,)*a,v)
    print(a,m, round(abs(m/prev),3) if prev else '', flush=True); prev=m
