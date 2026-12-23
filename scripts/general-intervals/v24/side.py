"""side realizations (= not t-realizations) of every unprotected t: number k, core partition, orbit, candidates."""
import sys,csv,pickle
from collections import Counter,defaultdict
sys.path.insert(0,'.')
from ref325 import T,realiz
D='./';rk=sys.argv[1];I=lambda s:T(int(v) for v in s.split(','))
ex=defaultdict(set)
for q in csv.DictReader(open(D+f'covers{rk}.tsv'),delimiter='\t'):
    if q['Ci'] in('C2','C3','C4'): ex[(q['type'],q['delta_no'])].add(q['sum_rel'])
def pats(R,c,x,e):
    """all core partitions over the choices of copies of c,x,e"""
    nm={c:'c',x:'x',e:'e'};need={c:3,x:1,e:1};out=set()
    cl=[Counter(g) for g in R]
    def ch(v,n,i):
        if i==len(cl): 
            if n==0: yield ()
            return
        for k in range(min(n,cl[i][v])+1):
            for r in ch(v,n-k,i+1): yield (k,)+r
    for a in ch(c,3,0):
        for b in ch(x,1,0):
            for d in ch(e,1,0):
                out.add('|'.join(sorted(('c'*a[i]+'x'*b[i]+'e'*d[i] for i in range(len(cl)) if a[i]+b[i]+d[i]),key=lambda s:(-len(s),s))))
    return frozenset(out)
out=[]
for q in csv.DictReader(open(D+f'delta{rk}.tsv'),delimiter='\t'):
    if q['prot_a']!='0' or q['prot_b']!='0': continue
    W,y=I(q['W']),I(q['y']);c,x,e=int(q['c']),int(q['x']),int(q['e'])
    A,B=Counter([T((c,c,c)),T((x,e))]),Counter([T((c,c)),T((c,x,e))])
    S=[R for R in map(lambda R:[T(g) for g in R],realiz(W,y)) if (A-Counter(R)) and (B-Counter(R))]
    key=(q['type'],q['delta_no'])
    out.append(dict(key=key,W=W,y=y,t=(c,x,e),size=int(q['|I|']),orb=int(q['orbit']),cand=3-len(ex.get(key,())),orba=q['orbit_atoms'],side=[(tuple(R),pats(R,c,x,e)) for R in S]))
pickle.dump(out,open(f'out/side{rk}.pkl','wb'))
print(rk,len(out));print('k: (orbits, cand==orb)')
for k in sorted({len(r['side']) for r in out}):
    L=[r for r in out if len(r['side'])==k];print(k,len(L),sorted(Counter((r['orb'],r['cand']) for r in L).items()))
