# for unprotected t, b != m outer atom: compare  b in orbit  vs  (M) fibre monochromatic for (m b)  and  (9) side branches avoid U_t
import sys,csv,itertools
from collections import Counter
sys.path.insert(0,'.')
from iv import realizations,setparts,interval
rows=[r for r in csv.DictReader(open(sys.argv[1]),delimiter='\t') if r['prot_a']=='0' and r['prot_b']=='0']
part,np_=int(sys.argv[2]),int(sys.argv[3]); rows=rows[part::np_]
C=Counter(); ex=[]
def branch(R):
    out=set()
    opts=[set(tuple(sorted(sum(b) for b in p)) for p in setparts(list(K))) for K in R]
    for ch in itertools.product(*opts): out.add(ch)
    return out
for r in rows:
    W=[int(v) for v in r['W'].split(',')]; y=[int(v) for v in r['y'].split(',')]
    c,x,e=int(r['c']),int(r['x']),int(r['e'])
    W0=list(W)
    for v in (c,c,c,x,e): W0.remove(v)
    y0=list(y); y0.remove(2*c); y0.remove(3*c)
    P0=interval(W0,y0)[0] if W0 else [()]
    core=[c,c,c,x,e]
    def val(groups):   # groups: list of tuples of core values -> element tuple with remaining core singletons
        L=list(core)
        for g in groups:
            for q in g: L.remove(q)
        return tuple(sorted([sum(g) for g in groups]+L))
    pairs={'m':(x,e),'a':(c,x),'b':(c,e)}
    D={'0':val([]),'k':val([(c,c)]),'h':val([(c,c,c)]),'v':val([(c,x,e)]),'t':val([(c,c,c),(x,e)]),
       'm':val([(x,e)]),'a':val([(c,x)]),'b':val([(c,e)]),'km':val([(c,c),(x,e)]),'ka':val([(c,c),(c,x)]),'kb':val([(c,c),(c,e)])}
    E={}
    for d,dv in D.items():
        for z in P0: E.setdefault(tuple(sorted(dv+z)),set()).add(d)
    side=[R for R in realizations(W,y) if not ((tuple([c]*3) in R and tuple(sorted((x,e))) in R) or ((c,c) in R and tuple(sorted((c,x,e))) in R))]
    bvals=set()
    for R in side:
        for ch in branch(R): bvals.add(tuple(sorted(sum(ch,()))))
    orb={tuple(sorted((x,e)))}|(set() if r['orbit_atoms']=='-' else {tuple(sorted(map(int,p.split(',')))) for p in r['orbit_atoms'].split(';')})
    for bn in ('a','b'):
        lab={'m':'M','km':'M',bn:'B','k'+bn:'B'}
        mono=all(len({lab.get(d,'0') for d in ds})==1 for ds in E.values())
        Ut={u for u,ds in E.items() if ds & {'m','km',bn,'k'+bn}}
        avoid=not (Ut & bvals)
        z0=tuple(sorted(W0)); am=tuple(sorted(D['m']+z0)); ab=tuple(sorted(D[bn]+z0))
        atom=not ({am,ab} & bvals)
        C[('atomtest',avoid,atom)]+=1
        ino=tuple(sorted(pairs[bn])) in orb
        C[(ino,mono,avoid)]+=1
        if ino!=(mono and avoid): ex.append((W,y,c,x,e,bn,ino,mono,avoid))
print(dict(C)); print(len(ex),ex[:4])
