import math, core, time
from partitions import partitions
bad=0; cnt=0
for n in range(10,13):
    for lam in partitions(n):
        if 1 not in lam or len(lam)>5: continue
        M=core.total_mu(lam); cnt+=1
        pred=(-1)**(n-1)*math.factorial(n-1)//math.prod(math.factorial(x) for x in lam)
        if M!=pred: bad+=1; print('FAIL',lam,M,pred)
print('simple-colour shapes checked',cnt,'failures',bad)
