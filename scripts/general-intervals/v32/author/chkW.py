"""moves.md, Proposition 38.7: checks. (1) exchange identity of step (d) on random data; (2) hypotheses and case split on Example 37.3."""
import random
from collections import Counter as C
random.seed(1)
# (1) R1 contains uuuv and F with sigma(F)=2u, u not in F  -> {uu, F+u+v} has the same content and sums
n=0
for _ in range(200000):
    u=random.randint(3,40);v=random.randint(1,60)
    F=[random.randint(1,2*u) for _ in range(random.randint(2,4))]
    if v==u or u in F or sum(F)!=2*u: continue
    n+=1
    assert C(F)+C([u,u,u,v])==C([u,u])+C(F+[u,v])
    assert C([sum(F),3*u+v])==C([2*u,sum(F)+u+v])
print('exchange identity, cases',n)
# (2)
R1=[(269,)*2,(269,269,340),(20,100,147,305),(168,179,286),(141,150,286),(55,196,286),(214,253,286),(242,249,286)]
R0=[(286,)*2,(286,286,286,20),(168,269,340),(55,253,269),(150,214,269),(179,269,305),(141,147,249),(100,196,242)]
W=sum((C(c) for c in R1),C());assert W==sum((C(c) for c in R0),C()) and C(map(sum,R1))==C(map(sum,R0))
X,Y,p,q=286,20,269,340
ov=lambda a,b:sum((C(a)&C(b)).values())>=2
U=R0[:2]
print('copies of X',W[X],'U1 in R1',not any(ov(c,e) for c in R1 for e in U),'U1 in R0',not any(ov(c,e) for c in R0[2:] for e in U),'pp in R0',(p,p) in R0)
for e in U:
    F=[c for c in R1 if sum(c)==sum(e)];print('partner of',e,'is',F,'disjoint',all(not set(f)&set(e) for f in F))
print('X-classes',sum(X in c for c in R1),'classes with Y',[c for c in R1 if Y in c])
