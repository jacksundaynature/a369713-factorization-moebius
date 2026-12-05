import sys, json
from binrec import M
res={}
for a in range(2,7):
    row=[]
    for v in range(4,23 if a<=4 else 17):
        row.append(M((2,)*a,v))
    res[a]=row
    print(a,row,flush=True)
    print("  ratios",[round(abs(row[i]/row[i-1]),3) for i in range(1,len(row)) if row[i-1]],flush=True)
json.dump(res,open('fixa.json','w'))
