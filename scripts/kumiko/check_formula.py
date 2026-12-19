from kumiko_core import *
import random
random.seed(1)
cases=[((5,)*5,5,()),((4,)*4,4,()),((3,3,3,1),10,(0,1,2)),((4,4,4,1),10,(0,1,2)),((3,3,3,3),10,(0,1,2)),
       ((2,2,1),4,()),((2,2,1),4,(0,)),((3,2,2,1),6,(0,1)),((1,1,1,1,1),4,())]
for _ in range(15):
    k=random.randint(1,4); m=tuple(random.randint(1,3) for _ in range(k)); n=random.randint(1,min(sum(m),6))
    L=tuple(i for i in range(k) if random.random()<0.5); cases.append((m,n,L))
bad=0
for m,n,L in cases:
    if len(m)**n>3e6: 
        print(m,n,L,'skip brute; formula',count_feasible_answers_formula(m,n,L)); continue
    d=answer_distribution(m,n,L); f=count_feasible_answers_formula(m,n,L)
    ok = len(d)==f and sum(d.values())==1
    bad+= not ok
    print(m,n,L,len(d),f,ok)
print('bad',bad)
