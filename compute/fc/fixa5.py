import sys, json
from binrec import M
a=int(sys.argv[1]); V=int(sys.argv[2])
row=[]
for v in range(3,V+1):
    row.append(M((2,)*a,v)); json.dump(row,open(f'row{a}.json','w')); print(v,row[-1],flush=True)
