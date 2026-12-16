"""Independent exact checks for REQ-267; Python standard library only."""
import itertools as it, collections as co, functools as ft, sys, time, json, resource, signal
sys.setrecursionlimit(20000)
START=time.monotonic()
def stop(*args): raise TimeoutError('20 minute computation limit')
signal.signal(signal.SIGALRM,stop); signal.alarm(1190)
# macOS rejects RLIMIT_AS here; check resident memory at each candidate.
def ck():
    if time.monotonic()-START>1180: stop()
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>3500*1024**2: raise MemoryError("3.5 GiB stop threshold")
def vec_le(a,b): return all(x<=y for x,y in zip(a,b))
def rank(t): return sum(sum(b)-1 for b in t)
def mass(t): return sum(map(sum,t))
def clean(t):
    if not t: return ()
    cols=[i for i in range(len(t[0])) if any(b[i] for b in t)]
    return tuple(sorted(tuple(b[i] for i in cols) for b in t))
@ft.lru_cache(None)
def canon(t):
    t=clean(t)
    if not t:return ()
    # Refine the two sides of the block-colour incidence matrix.
    k=len(t[0]); bc=[sum(b) for b in t]; cc=[sum(b[j] for b in t) for j in range(k)]
    for _ in range(k+len(t)):
        cs=[(cc[j],tuple(sorted((bc[i],b[j]) for i,b in enumerate(t) if b[j]))) for j in range(k)]
        d={v:i for i,v in enumerate(sorted(set(cs)))}; nc=[d[v] for v in cs]
        bs=[(bc[i],tuple(sorted((nc[j],v) for j,v in enumerate(b) if v))) for i,b in enumerate(t)]
        d={v:i for i,v in enumerate(sorted(set(bs)))}; nb=[d[v] for v in bs]
        if len(set(nc))==len(set(cc)) and len(set(nb))==len(set(bc)):
            cc=nc;break
        cc,bc=nc,nb
    groups=[[j for j in range(k) if cc[j]==c] for c in sorted(set(cc))]
    # Equal column vectors need not be permuted separately.
    choices=[]
    for g in groups:
        unique={}
        for p in it.permutations(g):
            key=tuple(tuple(b[j] for b in t) for j in p)
            unique.setdefault(key,p)
        choices.append(tuple(unique.values()))
    return min(tuple(sorted(tuple(b[j] for p in ps for j in p) for b in t)) for ps in it.product(*choices))
@ft.lru_cache(None)
def splits(b):
    out=set(); d=sum(b)
    if d==2:return ((),)
    for j,v in enumerate(b):
        if v:
            a=list(b);a[j]-=1;out.add((tuple(a),))
    for a in it.product(*(range(v+1) for v in b)):
        if 2<=sum(a)<=d-2:
            c=tuple(v-w for v,w in zip(b,a));out.add(tuple(sorted((a,c))))
    return tuple(out)
def lc(t):
    return {tuple(sorted(t[:i]+s+t[i+1:])) for i,b in enumerate(t) for s in splits(b)}
class Poset:
    def __init__(self,t,limit=None,labels=None):
        self.top=t; seen={t}; todo=[t]; raw={}
        while todo:
            z=todo.pop(); lo=lc(z);raw[z]=lo
            for q in lo:
                if q not in seen:
                    seen.add(q);todo.append(q)
                    if limit and len(seen)>limit:raise OverflowError
        self.el=sorted(seen,key=lambda z:(rank(z),z));self.idx={z:i for i,z in enumerate(self.el)}
        self.lo=[frozenset(self.idx[z] for z in raw[x]) for x in self.el]
        self.up=[set() for _ in self.el]
        for i,lo in enumerate(self.lo):
            for j in lo:self.up[j].add(i)
        self.up=list(map(frozenset,self.up));self.r=[rank(z) for z in self.el]
        self.lab=[() for z in self.el] if labels is None else [labels(z) for z in self.el]
        self.colors=wl(self.lo,self.up,[(r,len(l),len(u),lab) for r,l,u,lab in zip(self.r,self.lo,self.up,self.lab)])
        self.key=(len(self.el),tuple(sorted(co.Counter(self.colors).items())))
def wl(lo,up,base):
    # Exact nested invariant hashes, fixed rounds; collisions only enlarge search buckets.
    c=[hash(x) for x in base]
    for _ in range(8):c=[hash((c[i],tuple(sorted(c[j] for j in lo[i])),tuple(sorted(c[j] for j in up[i])))) for i in range(len(c))]
    return c
def isos(p,q,first=False):
    if p.key!=q.key:return
    n=len(p.el); groups=co.defaultdict(list)
    for j,c in enumerate(q.colors):groups[c].append(j)
    mapping={};used=set()
    # Rank order guarantees lower neighbours already mapped; exact Hasse check.
    order=sorted(range(n),key=lambda i:(p.r[i],len(groups[p.colors[i]]),-len(p.up[i])))
    def rec(k):
        if k==n:
            yield tuple(mapping[i] for i in range(n));return
        i=order[k];need=frozenset(mapping[j] for j in p.lo[i])
        for j in groups[p.colors[i]]:
            if j not in used and q.lo[j]==need:
                mapping[i]=j;used.add(j)
                yield from rec(k+1)
                used.remove(j);del mapping[i]
    g=rec(0)
    if first:
        ans=next(g,None)
        if ans is not None:yield ans
    else:yield from g
@ft.lru_cache(None)
def atoms(b):
    return frozenset(a for a in it.product(*(range(min(2,v)+1) for v in b)) if sum(a)==2)
def graph_atoms(t):return frozenset().union(*(atoms(b) for b in t)) if t else frozenset()
def graph_canon(edges):
    # Split colour-disjoint graph components before brute canonicalization.
    ed=clean(tuple(edges));k=len(ed[0]) if ed else 0; todo=set(range(k));parts=[]
    while todo:
        comp={min(todo)}; changed=True
        while changed:
            changed=False
            for e in ed:
                supp={i for i,v in enumerate(e) if v}
                if supp&comp and not supp<=comp:comp|=supp;changed=True
        todo-=comp;parts.append(canon(tuple(e for e in ed if any(e[i] for i in comp))))
    out=[];offset=0;total=sum(len(p[0]) for p in parts)
    for p in sorted(parts):
        k=len(p[0]);out.extend((0,)*offset+b+(0,)*(total-offset-k) for b in p);offset+=k
    return tuple(sorted(out))
def graphs(a):
    gs={()}
    for n in range(1,a+1):
        nxt=set()
        for g in gs:
            k=len(g[0]) if g else 0
            for i in range(k+1):
                for j in range(i,k+2):
                    # New labels must appear without gaps.
                    if j==k+1 and i!=k:continue
                    kk=max(k,j+1);e=[0]*kk;e[i]+=1;e[j]+=1
                    gg=tuple(b+(0,)*(kk-k) for b in g)
                    if tuple(e) not in gg:nxt.add(graph_canon(gg+(tuple(e),)))
        gs=nxt;print('atom graphs',n,len(gs),flush=True)
    return sorted(gs)
def candidates(r,a):
    for g in graphs(a):
        k=len(g[0]); aset=set(g); ms=[]
        for b in it.product(*(range(r+2) if any(e[j]==2 for e in g) else range(2) for j in range(k))):
            if 2<=sum(b)<=r+1 and atoms(b)<=aset:ms.append(b)
        ms.sort(key=lambda b:(sum(b),b)); bits={e:1<<i for i,e in enumerate(g)}
        masks=[sum(bits[e] for e in atoms(b)) for b in ms];goal=(1<<a)-1
        seen=set()
        def rec(rem,start,t,mask):
            if not rem:
                if mask==goal:
                    c=canon(t)
                    if c not in seen:seen.add(c);yield c
                return
            for i in range(start,len(ms)):
                w=sum(ms[i])-1
                if w>rem:break
                yield from rec(rem-w,i,t+(ms[i],),mask|masks[i])
        yield from rec(r,0,(),0)
def fmt(t):
    if not t:return '{}'
    names='uvwabcdefghi'
    return '{'+','.join(''.join(names[i]+(str(e) if e>1 else '') for i,e in enumerate(b) if e) for b in t)+'}'
def parse(s):
    chunks=s.split(',');names=sorted(set(c for c in s if c.isalpha()));out=[]
    for chunk in chunks:
        b=[0]*len(names);i=0
        while i<len(chunk):
            c=chunk[i];i+=1;num=''
            while i<len(chunk) and chunk[i].isdigit():num+=chunk[i];i+=1
            b[names.index(c)]+=int(num or 1)
        out.append(tuple(b))
    return tuple(sorted(out))
def good(p,q,f):return all((len(x)==1)==(len(q.el[f[i]])==1) for i,x in enumerate(p.el))
def twin_eligible(p,q,f):
    for i,z in enumerate(p.el):
        if (len(z)==1)!=(len(q.el[f[i]])==1):
            js=[j for j in range(len(p.el)) if j!=i and p.r[j]>=2 and p.lo[j]==p.lo[i]]
            if len(js)!=1:return False
            j=js[0]
            if not ((len(p.el[j])==1)!=(len(q.el[f[j]])==1)):return False
    return True

def local(mode):
    if mode=='s2':ss=['u3v,u2','u4v,u2']
    elif mode=='p44':
        ss=['u2v,u3','u2v,uvw','u2v,u2w2','u2v,uv3','u2v,u2wa']
        aa=['u2','uv','uv2','u2w','u2v']
        ss+=['u2v,'+a+','+b for i,a in enumerate(aa) for b in aa[i:]]
        ss+=['u2v,u2w,u2a','u2v,uv2,v2','u2v,u2w,uw']
    elif mode=='tiny':ss=['u5','u3,u2','u3,u3','u4,u2','u2v,u2','u2v,uv','u2v,uv2','u2v,u2w','u2v,u2v']
    targets=[(s,Poset(parse(s))) for s in ss]; buckets=co.defaultdict(list)
    for s,p in targets:buckets[(rank(p.top),len(graph_atoms(p.top)))].append((s,p))
    results={s:[] for s in ss}
    for (r,a),targs in buckets.items():
        print('BATCH',r,a,[s for s,p in targs],flush=True);total=0;sizeok=0
        for t in candidates(r,a):
            total+=1;ck()
            try:q=Poset(t,limit=max(len(p.el) for s,p in targs))
            except OverflowError:continue
            sizeok+=1
            for s,p in targs:
                if p.key!=q.key:continue
                fs=list(isos(p,q))
                if not fs:continue
                autos=list(isos(p,p))
                badsimple=sorted({fmt((b,)) for b in {b for z in p.el for b in z} if (b,) in p.idx and any(len(q.el[f[p.idx[(b,)]]])!=1 for f in fs)})
                eligible=[f for f in fs if twin_eligible(p,q,f)]
                fix=sum(any(good(p,q,tuple(f[b[i]] for i in range(len(f)))) for b in autos) for f in fs)
                fixelig=sum(any(good(p,q,tuple(f[b[i]] for i in range(len(f)))) for b in autos) for f in eligible)
                row={'partner':fmt(t),'vertices':len(q.el),'isomorphisms':len(fs),'bad_simple':badsimple,'eligible':len(eligible),'fixable':fix,'fixable_eligible':fixelig}
                results[s].append(row);print(s,row,flush=True)
        print('BATCH_DONE',r,a,'candidates',total,'within_size_limit',sizeok,flush=True)
    print('RESULT',json.dumps(results,sort_keys=True),flush=True)
    if mode=='p44':
        for s,p in targets:
            target=(parse(s)[0],) # Select by explicit exponents in original colour order.
            k=len(p.top[0]); b=tuple(2 if c=='u' else 1 if c=='v' else 0 for c in sorted(set(c for c in s if c.isalpha())))
            assert all('{'+''.join('uvwabcdefghi'[i]+(str(e) if e>1 else '') for i,e in enumerate(b) if e)+'}' not in row['bad_simple'] for row in results[s]),s
    print('DONE seconds',round(time.monotonic()-START,3),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if __name__=='__main__':local(sys.argv[1])

def intparts(n,low=1):
    if n==0:yield ()
    for j in range(low,n+1):
        for p in intparts(n-j,j):yield (j,)+p

def tops_mass(bound):
    yield ()
    for n in range(2,bound+1):
        seen=set();raw=0
        for lam in intparts(n):
            ms=sorted(b for b in it.product(*(range(e+1) for e in lam)) if sum(b)>=2)
            def rec(rem,start,t):
                if not any(rem):yield t;return
                for i in range(start,len(ms)):
                    b=ms[i]
                    if vec_le(b,rem):yield from rec(tuple(e-v for e,v in zip(rem,b)),i,t+(b,))
            for t in rec(lam,0,()):
                raw+=1;c=canon(t)
                if c not in seen:seen.add(c);yield c
        print('MASS',n,'raw',raw,'types',len(seen),flush=True)

def nf(t):
    out=[]
    for i,b in enumerate(t):
        d=sum(b);high=[j for j,v in enumerate(b) if v in (3,4) and d-v in (0,1)]
        if high and all(c[high[0]]<=1 for h,c in enumerate(t) if h!=i):
            j=high[0];a=[0]*len(b);a[j]=2;c=list(b);c[j]-=1;out.extend((tuple(a),tuple(c)))
        else:out.append(b)
    t=tuple(out);out=[]
    for i,b in enumerate(t):
        if sorted(v for v in b if v)==[1,2] and all(not atoms(b)&atoms(c) for h,c in enumerate(t) if h!=i):
            j=b.index(2);a=[0]*len(b);a[j]=2;c=list(b);c[j]-=1;out.extend((tuple(a),tuple(c)))
        else:out.append(b)
    return canon(tuple(out))

class MonoPoset:
    def __init__(self,t):
        self.top=t
        ms=set()
        for b in t:ms.update(c for c in it.product(*(range(v+1) for v in b)) if sum(c)>=2)
        self.el=sorted(ms,key=lambda b:(sum(b),b));self.idx={b:i for i,b in enumerate(self.el)};n=len(ms)
        self.lo=[frozenset(j for j,c in enumerate(self.el) if sum(c)==sum(b)-1 and vec_le(c,b)) for b in self.el]
        self.up=[set() for b in self.el]
        for i,l in enumerate(self.lo):
            for j in l:self.up[j].add(i)
        self.r=[sum(b)-1 for b in self.el]
        self.ideals=[Poset((b,)).el for b in self.el]
        self.colors=wl(self.lo,self.up,[(sum(b),t.count(b),len(self.ideals[i])) for i,b in enumerate(self.el)])
        self.key=(n,tuple(sorted(co.Counter(self.colors).items())))

def findpsi(p,q):
    for f in isos(p,q):
        yes=True
        for i,zs in enumerate(p.ideals):
            b=q.el[f[i]]
            for z in zs:
                image=[q.el[f[p.idx[c]]] for c in z]
                if any(sum(c[j] for c in image)>b[j] for j in range(len(b))):yes=False;break
            if not yes:break
        if yes:return f
    return None

def connected(t):
    if not t:return False
    reached={0}
    while True:
        new={j for i in reached for j in range(len(t)) if atoms(t[i])&atoms(t[j])}|reached
        if new==reached:return len(new)==len(t)
        reached=new

def main8():
    bins=co.defaultdict(list);classes=[];records=[];changed=0;disconnected=0;psicheck=0
    for n,t in enumerate(tops_mass(8)):
        ck();p=Poset(t);nt=nf(t)
        assert nf(nt)==nt
        changed+=nt!=t;disconnected+= bool(t) and not connected(t)
        found=None
        for ci in bins[p.key]:
            if next(isos(p,classes[ci]['pos'],first=True),None) is not None:found=ci;break
        if found is None:
            found=len(classes);bins[p.key].append(found)
            classes.append({'pos':p,'mono':MonoPoset(nt),'count':0,'tops':[],'nf':nt})
        else:
            psicheck+=1
            assert findpsi(MonoPoset(nt),classes[found]['mono']) is not None,('NO_PSI',fmt(t),fmt(classes[found]['pos'].top))
        classes[found]['count']+=1;classes[found]['tops'].append(t)
        # Verify N itself preserves the interval, including cases with mass > 8.
        if nt!=t:assert next(isos(p,Poset(nt),first=True),None) is not None,('NF_FAIL',fmt(t))
        records.append((t,found))
        if n%100==0:print('PROGRESS',n,'classes',len(classes),'seconds',round(time.monotonic()-START,2),flush=True)
    # Distinct abstract classes cannot be merged by a psi, by Theorem I.
    sizes=co.Counter(c['count'] for c in classes)
    pairs=sum(c['count']*(c['count']-1)//2 for c in classes)
    print('MAIN_RESULT',json.dumps({'tops':len(records),'classes':len(classes),'class_sizes':dict(sizes),'same_class_pairs':pairs,'psi_to_representative_checks':psicheck,'normalization_changed':changed,'nonconnected_nonempty':disconnected}),flush=True)
    # All partners of rank <= 4 lie within this mass range. Extract C base.
    for deg in range(2,7):
        for c in classes:
            singles=[t for t in c['tops'] if len(t)==1 and mass(t)==deg]
            multis=[t for t in c['tops'] if len(t)>=2]
            if singles and multis:print('SINGLE_PARTNERS',fmt(singles[0]),[fmt(t) for t in multis],flush=True)
    for s in ['u6','u5,u2','u4v2','u3v2,v2','u4vw','u3vw,uv']:
        t=parse(s);p=Poset(t)
        print('C6_INVARIANT',s,'size',len(p.el),'rank_counts',dict(co.Counter(p.r)),'coatom_LC',sorted(len(p.lo[j]) for j in p.lo[-1]),flush=True)
    print('DONE seconds',round(time.monotonic()-START,3),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
