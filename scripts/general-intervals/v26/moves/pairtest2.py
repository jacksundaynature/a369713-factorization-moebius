"""random faithful pairs with isomorphic diagrams, not joined by a local gluing: is there an isomorphism that is a move (N) / (N*)?  Otherwise print the smallest non-group sets."""
import sys
sys.argv=[sys.argv[0],'none',sys.argv[1],sys.argv[2]]
src=open('randtest.py').read().split("if mode=='lemma':")[0];exec(src)
from runpairs import colored
pool=defaultdict(list);seen=Counter()
for P in gen(10,220,2):
    key=(len(P.D),P.n,T(Counter(P.c0).items()),T(sorted(len(v) for v in P.fib.values())),T(Counter(len(x) for x in P.uc).items()))
    if any(isos(colored(Q),colored(P),1) for Q in pool[key]): continue      # known gluing class
    for Q in pool[key]:
        I=isos(Q,P,3000)
        if not I: continue
        r='none';ex=None
        for a in I:
            X,X1,_=canon(Q,P,a)
            if any(shape(g) is None for g in X|X1): 
                if ex is None or len(X)+len(X1)<ex[0]: ex=(len(X)+len(X1),sorted(X),sorted(X1))
                continue
            if not(hyp(Q,X)+hyp(P,X1)): r='N';break
            if not(hypstar(Q,X)+hypstar(P,X1)): r='N*'
            elif ex is None or len(X)+len(X1)<ex[0]: ex=(len(X)+len(X1),sorted(X),sorted(X1))
        st[r,len(P.R)]+=1
        if r=='none' and seen["p"]<40:
            seen['p']+=1;print('NONE rank',len(P.W)-len(P.y),Q.W,Q.y,'|',P.W,P.y,'R',len(P.R),'isos',len(I),'min',ex,'common',len(set.intersection(*[set(R) for R in P.R])),flush=True)
    pool[key].append(P)
print(seed,dict(st),'classes',sum(map(len,pool.values())))
