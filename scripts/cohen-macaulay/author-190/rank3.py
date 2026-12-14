"""Definition-based search for disconnected rank-three open intervals."""
import sys, json, time
sys.dont_write_bytecode = True
sys.path.insert(0, '../REQ-183')
from topology import Poset, bottom, intparts, bits

def disconnected(P, i, j):
    mask=P.interval(i,j)
    left=mask; components=[]
    while left:
        seed=left & -left; todo=seed; seen=0
        while todo:
            bit=todo & -todo; todo ^= bit
            if seen & bit: continue
            seen |= bit; v=bit.bit_length()-1
            todo |= (P.up[v] | P.down[v]) & mask & ~seen
        components.append(list(bits(seen))); left &= ~seen
    return components

def check(shape):
    start=time.monotonic(); P=Poset(bottom(shape)); count=0; bad=[]
    for i in range(P.N):
        for j in bits(P.up[i]):
            if P.rank[j]-P.rank[i]!=3: continue
            count+=1; cc=disconnected(P,i,j)
            if len(cc)>1:
                bad.append(dict(lower=P.p[i],upper=P.p[j],components=[[P.p[k] for k in c] for c in cc]))
    return dict(shape=shape,nodes=P.N,rank3=count,bad_count=len(bad),witness=bad[:1],seconds=time.monotonic()-start)

if __name__=='__main__':
    shapes=[tuple(map(int,s.split(','))) for s in sys.argv[1:]]
    if not shapes: shapes=[s for n in range(2,11) for s in intparts(n) if min(s)>=2]+[(n,) for n in range(11,20)]
    for s in shapes:
        out=check(s)
        with open('rank3.jsonl','a') as f: f.write(json.dumps(out)+'\n')
        print(json.dumps(out),flush=True)
