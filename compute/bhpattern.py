# For x and a target created-size sequence s, find chains with that sequence and test criticality.
import sys
from collections import Counter
sys.setrecursionlimit(10000)
from bhmorse import analyse
def sym(t): return tuple(sorted(t,reverse=True))
def realize(x,s):
    def go(u,i,acc):
        if i==len(s): yield acc; return
        seen=set()
        for a in range(len(u)):
            for b in range(a+1,len(u)):
                if u[a]+u[b]==s[i]:
                    v=sym(u[:a]+u[a+1:b]+u[b+1:]+(s[i],))
                    if v in seen: continue
                    seen.add(v); yield from go(v,i+1,acc+(v,))
    yield from go(x,0,(x,))
def inv(s): return sum(1 for i in range(len(s)) for j in range(i+1,len(s)) if s[i]>s[j])
if __name__=="__main__":
    x=tuple(map(int,sys.argv[1].split(","))); s=list(map(int,sys.argv[2].split(",")))
    found=0
    for C in realize(sym(x),s):
        c,I,J=analyse(C)
        if c: found+=1
    print("x",x,"s",s,"inv",inv(s),"r",len(s),"critical realisations",found)
