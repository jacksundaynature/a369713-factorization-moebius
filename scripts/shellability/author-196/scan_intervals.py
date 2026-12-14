"""Find small intervals with no RAO; no inference from a greedy failure."""
import json, sys, signal, time
from rao_search import build, dual_data, Search, bits

shape = tuple(map(int,sys.argv[1].split(',')))
dual = '--dual' in sys.argv
signal.alarm(300)
p,c,u = build(shape)
if dual:
    p,c,u = dual_data(p,c,u)
down=[0]*len(p)
for x in range(len(p)):
    for y in bits(u[x]): down[y] |= 1 << x
bad=[]
start=time.monotonic()
for top in range(len(p)):
    if top == len(p)-1: continue
    cc=[[a for a in aa if down[top] & (1<<a)] for aa in c]
    uu=[m & down[top] for m in u]
    s=Search(cc,uu)
    for x in reversed(list(bits(down[top]))):
        if s.solve(x,0) is None:
            rec={'bottom':x,'top':top,'size':bin(uu[x]).count('1'),
                 'rank':abs(len(p[x])-len(p[top])),'u':p[x],'v':p[top]}
            bad.append(rec)
            print(json.dumps(rec),flush=True)
print('done',shape,dual,'bad',len(bad),'seconds',time.monotonic()-start,flush=True)
with open('interval_failures_'+'_'.join(map(str,shape))+('_dual' if dual else '')+'.json','w') as f:
    json.dump(bad,f)
