import sys
from math import factorial
from collections import Counter
from bh import maximal_chains, critical_count
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1]); maxb=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'size'
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f],reverse=True)):m for f,m in zip(F,mu)}
def tup(l): return tuple(sorted(l,reverse=True))
def covers(y):
    l=list(y); s=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s.add(tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]))
    return sorted(s)
def label(y,z):
    new=(Counter(z)-Counter(y))
    s=list(new.elements())[0]
    if mode=='size': return (s,z)
    if mode=='negsize': return (-s,z)
def ordc(p):
    c=Counter(p); r=factorial(len(p))
    for v in c.values(): r//=factorial(v)
    return r
top=(K,)
stats=[0,0,0]; worst=0; maxcrit=0; maxmu=0; sumcrit=0; summu=0
for x,m in sorted(MU.items()):
    if len(x)<3 or len(x)>maxb: continue
    if '--ones' not in sys.argv and 1 in x: continue
    ch=maximal_chains(x,top,covers,label)
    cr=critical_count(ch); tot=sum(cr.values())
    euler=sum(((-1)**d)*c for d,c in cr.items())
    # reduced Euler char of open interval = mu ; with dims d: mu = sum (-1)^d c_d
    ok= (euler==m)
    stats[0]+=1; stats[1]+=ok; stats[2]+= (tot==abs(m))
    worst=max(worst, tot/ordc(x)); maxcrit=max(maxcrit,tot); maxmu=max(maxmu,abs(m)); sumcrit+=tot; summu+=abs(m)
print(K,mode,"intervals",stats[0],"euler==mu",stats[1],"#crit==|mu|",stats[2],"max #crit/ord",round(worst,3),"maxcrit",maxcrit,"maxmu",maxmu,"sumcrit",sumcrit,"summu",summu)
