import json, glob
from math import factorial, comb
D={}
for f in ['data_Z.jsonl']+sorted(glob.glob('data_Z_sym*.jsonl')):
    for r in map(json.loads,open(f)):
        D[tuple(r['lam'])]=r
def C(l): return D[l]['C'] if l in D else None
print("one colour (n):",[C((n,)) for n in range(1,13) if (n,) in D])
print("(1^n):",[C((1,)*n) for n in range(1,13) if (1,)*n in D])
for a in range(1,8):
    print(f"(a={a},1^j):",[C((a,)+(1,)*j) for j in range(0,10) if (a,)+(1,)*j in D])
print("(2^m):",[C((2,)*m) for m in range(1,7) if (2,)*m in D])
print("(2,2,1^j):",[C((2,2)+(1,)*j) for j in range(0,9) if (2,2)+(1,)*j in D])
for b in range(1,6):
    print(f"(a,{b}):",[C((a,b)) for a in range(b,12) if (a,b) in D])
