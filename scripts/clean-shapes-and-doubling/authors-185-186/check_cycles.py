from doubling import *
def cycle(P,mu,w):
    L=len(w);y=len(mu);x=y+1;cols=[x]+list(w);vs=[tuple(int(i==c) for i in range(y+2)) for c in cols];ss=[]
    for mask in range(1<<L):
        bs=[];b=vs[0]
        for j in range(L):
            if mask>>j&1:b=add(b,vs[j+1])
            else:bs.append(b);b=vs[j+1]
        bs.append(b);ss.append(P.idx[canon(bs)])
    z=co.Counter()
    for pm in it.permutations(range(L)):
        sg=(-1)**sum(pm[i]>pm[j] for i in range(L) for j in range(i+1,L));ms=0;c=[]
        for j in pm[:-1]:ms|=1<<j;c.append(ss[ms])
        z[tuple(c)]+=sg
    return {c:a for c,a in z.items() if a}

def critical(P,mu,w):
    y=len(mu);x=y+1;p=bottom(mu+(1,1));cs=[]
    for c in w[:-1]:
        b=next(b for b in p if b[x]);u=tuple(int(i==c) for i in range(y+2));rest=list(p);rest.remove(b);rest.remove(u);rest.append(add(b,u));p=canon(rest);cs.append(P.idx[p])
    return tuple(cs)
out={};count=0
for mu in [(1,),(2,),(3,),(4,),(1,1),(2,1),(2,2),(1,1,1,1)]:
    P=Poset(bottom(mu+(1,1)));tau=[P.idx[canon(b[:-2]+(b[-1],b[-2]) for b in p)] for p in P.p]
    ws=words(mu);crit={critical(P,mu,w):w for w in ws}
    for w in ws:
        z=cycle(P,mu,w);bd=co.Counter()
        for c,a in z.items():
            for i in range(len(c)):bd[c[:i]+c[i+1:]]+=(-1)**i*a
        assert not any(bd.values())
        assert {crit[c]:a for c,a in z.items() if c in crit}=={w:1}
        tz={tuple(tau[i] for i in c):a for c,a in z.items()}
        assert {crit[c]:a for c,a in tz.items() if c in crit}==action(w,len(mu));count+=1
    h=homology(P,reduce=False)['H'];assert h=={sum(mu)-1:(len(ws),[])}
    out[str(mu)]=len(ws)
print(json.dumps({'cycles':count,'cases':out}));open('cycle_checks.json','w').write(json.dumps({'cycles':count,'cases':out}))
