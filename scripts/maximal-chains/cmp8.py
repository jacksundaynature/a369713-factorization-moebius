import json, time
from core import partitions
import brute
D={tuple(r['lam']):r for r in map(json.loads,open('data_Z.jsonl'))}
bad=0
for lam in partitions(8):
    N,C,b,mu=brute.analyse(lam); r=D[lam]
    ok=(N,C,list(b))==(r['N'],r['C'],r['b'])
    bad+= not ok
    print(lam,N,C,mu,ok,flush=True)
print("mismatches",bad)
