import sys, itertools
from collections import Counter
def setparts(lst):
    if not lst: yield []; return
    f=lst[0]
    for p in setparts(lst[1:]):
        for i in range(len(p)): yield p[:i]+[[f]+p[i]]+p[i+1:]
        yield [[f]]+p
def realizations(W,y):
    W=sorted(W); res=set()
    def rec(rem,ys,acc):
        if not ys:
            if not rem: res.add(tuple(sorted(acc)))
            return
        f=rem[0]; rest=rem[1:]
        for k in range(len(rest)+1):
            for S in set(itertools.combinations(range(len(rest)),k)):
                s=f+sum(rest[i] for i in S)
                if s in ys:
                    y2=list(ys); y2.remove(s)
                    rec([rest[i] for i in range(len(rest)) if i not in S],y2,acc+[tuple(sorted([f]+[rest[i] for i in S]))])
    rec(W,sorted(y),[]); return res
def interval(W,y):
    E=set()
    for R in realizations(W,y):
        opts=[]
        for C in R:
            opts.append(set(tuple(sorted(sum(b) for b in p)) for p in setparts(list(C))))
        for ch in itertools.product(*opts):
            E.add(tuple(sorted(sum(ch,()))))
    E=list(E); ix={e:i for i,e in enumerate(E)}; cov=set()
    for e in E:
        for i,j in itertools.combinations(range(len(e)),2):
            z=list(e); a=z[j]; b=z[i]; del z[j]; del z[i]; z.append(a+b); z=tuple(sorted(z))
            if z in ix: cov.add((ix[e],ix[z]))
    return E,cov
if __name__=='__main__':
    import networkx as nx
    A=([1,2,2,3,5,5,5,5,6,6,8,9,9],[4,7,10,12,15,18])
    B=([1,3,8,8,8,8,9,9,12,13,13,15],[16,19,21,24,27])
    G=[]
    for W,y in (A,B):
        print(sum(W),sum(y),'reals',sorted(realizations(W,y)))
        E,c=interval(W,y); print('|P|',len(E),'covers',len(c))
        g=nx.DiGraph(); g.add_nodes_from(range(len(E))); g.add_edges_from(c); G.append(g)
    print('iso',nx.is_isomorphic(G[0],G[1]))
