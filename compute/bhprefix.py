# Fix a prefix of created sizes, enumerate all completions to (k), keep critical ones, report max inv.
import sys
from collections import Counter
sys.setrecursionlimit(10000)
from bhmorse import analyse, covers
from bhpattern import realize, inv, sym
def newpart(u,v):
    cu=Counter(u); cv=Counter(v); return max(p for p in cv if cv[p]>cu[p])
x=sym(tuple(map(int,sys.argv[1].split(',')))); pre=list(map(int,sys.argv[2].split(','))); k=sum(x)
best=(-1,None); n=0
def comp(C):
    u=C[-1]
    if u==(k,): yield C; return
    for v in covers(u): yield from comp(C+(v,))
for P in realize(x,pre):
    for C in comp(P):
        c,I,J=analyse(C)
        if not c: continue
        n+=1; s=[newpart(C[i],C[i+1]) for i in range(len(C)-1)]
        if inv(s)>best[0]: best=(inv(s),s)
print('x',x,'k',k,'critical completions',n,'max inv',best[0],'r',len(x)-1,'ratio %.3f'%(best[0]/(len(x)-1)),best[1])
