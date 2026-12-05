import sys, json
from binrec import M, _M
a=int(sys.argv[1]); V=int(sys.argv[2])
row=[]
for v in range(4,V+1):
    row.append(M((2,)*a,v))
    r = round(abs(row[-1]/row[-2]),4) if len(row)>1 and row[-2] else ''
    print(a,v,row[-1],r,flush=True)
