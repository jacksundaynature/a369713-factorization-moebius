import sys, math, collections
from keys import tree_and_order, key
from collections import Counter
for fn in sys.argv[1:]:
    keys=collections.Counter(); best=(0,None); ent=(0.0,None)
    for l in open(fn):
        f=l.split()[1:]; C=[tuple(map(int,p.split(','))) for p in f]
        if len(C[0])<3: continue
        kk=key(C); keys[kk]+=1
        t,order=tree_and_order(C)
        bys=collections.defaultdict(list)
        for r in order: bys[eval(r)[0]].append(r)
        e=0.0
        for s,ids in bys.items():
            n=len(ids); c=Counter(ids); m=math.factorial(n)
            for v in c.values(): m//=math.factorial(v)
            e+=math.log(m)
        if e>ent[0]: ent=(e,C)
    mx=max(keys.values()); arg=[k for k,v in keys.items() if v==mx][0]
    print(fn,"max class",mx,"at x=",arg[0],"| max tie entropy %.3f nats (= log %.0f)"%(ent[0],math.exp(ent[0])),"at", ' > '.join(','.join(map(str,p)) for p in ent[1]) if ent[1] else '')
