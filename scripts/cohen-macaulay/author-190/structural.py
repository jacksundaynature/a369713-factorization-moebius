import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,'../REQ-183')
from topology import Poset,bottom,bits
P=Poset(bottom((4,)))
t=P.idx[((2,),(2,))]
assert bin(P.down[t]).count('1')==3
Q=Poset((((1,0,0)),((0,1,0)),((1,1,0)),((0,0,1))))
assert Q.N==14
print('Lower-product counterexample: 3 != 4; upper-type counterexample: 14 != 15.')

def core(s):return tuple(x for x in s if x>1)
def contains(s,t):return len(s)>=len(t) and all(x>=y for x,y in zip(s,t))
forbidden=[(15,),(8,2),(4,4),(4,2,2),(2,2,2,2)]
maximal=[(14,),(7,3),(3,3,3)]
from topology import intparts
counts=[]
for n in range(1,31):
    positive=0
    for s in intparts(n):
        c=core(s)
        a=not any(contains(c,b) for b in forbidden)
        b=not c or any(contains(m,c) for m in maximal)
        assert a==b,(s,a,b)
        positive+=a
    counts.append(dict(n=n,total=sum(1 for _ in intparts(n)),integral_CM=positive))
json.dump(counts,open('shape_counts.json','w'))
print(json.dumps(counts[:10]))
