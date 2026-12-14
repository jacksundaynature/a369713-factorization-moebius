"""Random root-order trials; each child RAO is solved exactly.
Failure is only heuristic. Successful output is a full RAO certificate.
"""
import random, time, signal, json
from rao_search import *
signal.alarm(180)
p,c,u=build((3,3,3));p,c,u=dual_data(p,c,u)
s=Search(c,u);rng=random.Random(196)
start=time.monotonic();best=0
for trial in range(10000):
    seq=[];earlier_up=0;left=list(c[0])
    while left:
        rng.shuffle(left)
        if trial%3==0 and 11 in left:
            left.remove(11);left.insert(0,11)
        good=None
        for a in left:
            old=s.cm[a]&earlier_up
            witnessed=0
            for z in bits(old):witnessed |= u[z]
            if (u[a]&earlier_up)&~witnessed:continue
            if s.solve(a,old) is None:continue
            good=a;break
        if good is None:break
        left.remove(good);seq.append(good);earlier_up|=u[good]
    if len(seq)>best:
        best=len(seq);print('trial',trial,'best',best,'states',len(s.memo),'seconds',time.monotonic()-start,flush=True)
    if not left:
        s.memo[(0,0)]=seq
        record={'shape':[3,3,3],'dual':True,'status':'yes','partitions':p,'certificate':s.certificate(),'trial':trial,'seconds':time.monotonic()-start}
        json.dump(record,open('rao_3_3_3_dual_trials.json','w'))
        print('SUCCESS',seq,flush=True)
        break
else:print('NO SUCCESS',flush=True)
