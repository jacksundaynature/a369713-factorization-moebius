"""moves.md, Section 38: read Example 38.4 from the text; check contents, sums, ranks, renaming tables; check Example 38.8 (all realizations by enumeration)."""
import re
from collections import Counter as C
from itertools import combinations
s=open('../../../../papers/general-intervals/moves.md').read();s=s[s.index('## The moves (R) and (R+) do not suffice, and'):]
def ex(t):
    c=C()
    for a in t.split(','):
        b=a.strip().split('^');c[int(b[0])]+=int(b[1]) if len(b)>1 else 1
    return c
g=lambda n:ex(re.search(n+r'=\\lbrace([\d,^]*)\\rbrace',s)[1]);sm=lambda c:sum(k*v for k,v in c.items());K={}
for l in s.split('\n'):
    m=re.match(r'\| \$([AB])\$ \|',l)
    if m:
        W,y=g('W_'+m[1]),g('y_'+m[1])
        for i,c in enumerate(l.split('|')[2:4]):
            r=[ex(t) for t in re.findall(r'\\lbrace([\d,^]*)\\rbrace',c)];K[m[1],1-i]=r
            print(m[1],'R%d'%(1-i),'content',sum(r,C())==W,'sums',C(map(sm,r))==y,len(r),'size',sum(W.values()),'rank',sum(W.values())-sum(y.values()))
P=[]
for l in s.split('\n'):
    if re.match(r'\| \$\d+,',l):
        c=[tuple(map(int,x.strip(' $').split(','))) for x in l.strip('| ').split('|')];P+=[(c[0],c[1],1),(c[2],c[3],0)]
m={};ok=True
for a,b,i in P:
    ok&=C(a) in K['A',i] and C(b) in K['B',i]
    for k in range(2,len(a)+1):
        for I in combinations(range(len(a)),k):
            x,z=tuple(sorted(a[j] for j in I)),tuple(sorted(b[j] for j in I));ok&=m.setdefault(x,z)==z
print('renaming: classes',len(P),'ok',ok,'injective',len(set(m.values()))==len(m),len(m))
def reals(W,y):
    out=set()
    def go(W,y,acc):
        if not y: 
            if not W: out.add(tuple(sorted(acc)))
            return
        t=y[0]
        for r in range(1,len(W)+1):
            for c in {tuple(sorted(c)) for c in combinations(W,r) if sum(c)==t}:
                q=list(W)
                for e in c: q.remove(e)
                go(q,y[1:],acc+[c])
    go(sorted(W),sorted(y),[]);return out
u,v,x,yy=10**3,10**4,10**5,10**6;P1=[(101,103,113),(107,109,127)];P0=[(101,107,109),(103,113,127)]
for n,T in (('A',[(u,)*3+(v,),(x,)*4+(yy,)]),('B',[(u,u),(u,u,v),(x,x),(x,x,x,yy)])):
    W=[e for c in P1+T for e in c];y=[sum(c) for c in P1+T];R=reals(W,y);S={sum(c) for r in R for D in r for k in range(2,len(D)+1) for c in combinations(D,k)}
    print('38.8',n,len(W),'realizations',len(R),'as stated',R=={tuple(sorted(tuple(sorted(c)) for c in p+T)) for p in (P1,P0)},'sum-free',not S&set(W))
