import sys, json
from binrec import M
v=int(sys.argv[1]); A=int(sys.argv[2])
out=[]
for a in range(0,A+1):
    out.append(M((2,)*a,v) if a else 1)
    json.dump(out,open(f'seq{v}.json','w'))
    print(a,out[-1],flush=True)
