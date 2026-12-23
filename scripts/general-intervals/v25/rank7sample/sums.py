import sys,re
from collections import Counter
C=Counter();seen=set();nd=Counter();sd=Counter();o=Counter();n=0;tp=Counter();bad=[];sz=[]
for f in sys.argv[1:]:
    for l in open(f):
        v=l.split()
        if 'S' not in v: continue
        k=tuple(v[2:7])
        if k in seen: continue
        seen.add(k);n+=1;g=lambda w,j=1:v[v.index(w)+j]
        for z in (g('S'),g('S',2)): C[z.split(':')[1]]+=1
        nd[g('ndelta')]+=1;s=int(g('side'));sd['0' if s==0 else '1+']+=1;o[len(g('orb'))//2]+=1;tp[(int(g('Tp',2))>0 and int(g('ndelta'))>1)]+=1;sz.append(int(g('size')))
        if re.search('FAIL|DIFF',l): bad.append(l)
print('t',n,'types',len({k[:2] for k in seen}),'(orbit,M,9):',dict(C),'\nndelta',dict(nd),'side',dict(sd),'orbit',dict(o),'nontrivial Tprime',tp[True],'size',min(sz),max(sz),'bad',len(bad));print(*bad[:3])
