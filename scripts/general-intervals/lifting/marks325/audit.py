"""Mark alignment experiments; build split edges independently of diagram code."""
import pickle, json, signal, sys, time
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

@lru_cache(None)
def split_group(g):
    c = Counter(g); ks = sorted(c)
    out = set()
    for ns in product(*(range(c[k]+1) for k in ks)):
        a = tuple(k for k,n in zip(ks,ns) for _ in range(n))
        if not a or len(a)==len(g): continue
        b = tuple(k for k,n in zip(ks,ns) for _ in range(c[k]-n))
        out.add(tuple(sorted(h for h in (a,b) if len(h)>1)))
    return tuple(out)

@lru_cache(None)
def split_family(f):
    out=set()
    for g in set(f):
        rest=list(f); rest.remove(g)
        for ps in split_group(g): out.add(tuple(sorted(rest+list(ps))))
    return frozenset(out)

def build(t):
    m,rs,fs=t
    ds=set(rs); stack=list(rs)
    while stack:
        for f in split_family(stack.pop()):
            if f not in ds: ds.add(f); stack.append(f)
    ds=sorted(ds,key=lambda f:(sum(len(g)-1 for g in f),f))
    ix={f:i for i,f in enumerate(ds)}; roots=list(range(len(ds)))
    for fb in list(fs)+[rs]:
        a=min(ix[f] for f in fb)
        for f in fb: roots[ix[f]]=a
    ids={}; q=[ids.setdefault(a,len(ids)) for a in roots]
    lo=[set() for _ in ids]; fibers=defaultdict(list)
    for i,f in enumerate(ds):
        fibers[q[i]].append(f)
        lo[q[i]].update(q[ix[h]] for h in split_family(f))
    ranks=[]; down=[]
    for i,L in enumerate(lo):
        ranks.append(0 if not L else ranks[next(iter(L))]+1)
        s={i}
        for j in L: s.update(down[j])
        down.append(frozenset(s))
    up=[set() for _ in lo]
    for i,L in enumerate(lo):
        for j in L: up[j].add(i)
    marks={}; details={}
    for v,ff in fibers.items():
        if ranks[v]!=3 or len(ff)!=2: continue
        for f in ff:
            if len(f)!=2: continue
            triple=next((g for g in f if len(g)==3 and len(set(g))==1),None)
            pair=next((g for g in f if len(g)==2),None)
            if triple is None or pair is None or len(set(pair))!=2 or triple[0] in pair: continue
            c=triple[0]; expected=tuple(sorted(((c,c),tuple(sorted((c,)+pair)))))
            if expected not in ff: continue
            a=q[ix[(pair,)]]; marks[v]=a
            atoms=[x for x in down[v] if ranks[x]==1]
            center=q[ix[((c,c),)]]
            outer=sorted(set(atoms)-{center})
            ks={a:next(z for z in down[v] if ranks[z]==2 and lo[z]=={center,a}) for a in outer}
            details[v]=(center,outer,ks)
    return dict(t=t,lo=lo,up=up,ranks=ranks,down=down,marks=marks,details=details,fibers=dict(fibers),ds=ds,q=q)

def colors(p):
    h=[(p['ranks'][i],len(p['lo'][i]),len(p['up'][i])) for i in range(len(p['lo']))]
    h=[hash(x) for x in h]
    for _ in range(len(h)):
        new=[hash((h[i],tuple(sorted(h[j] for j in p['lo'][i])),tuple(sorted(h[j] for j in p['up'][i])))) for i in range(len(h))]
        if len(set(new))==len(set(h)): return new
        h=new
    return h

def maps(p,q,marked=False):
    if len(p['lo'])!=len(q['lo']): return
    hp,hq=colors(p),colors(q)
    if Counter(hp)!=Counter(hq): return
    n=len(hp); by=defaultdict(list)
    for j,h in enumerate(hq): by[h].append(j)
    order=sorted(range(n),key=lambda i:(p['ranks'][i],len(by[hp[i]]),i))
    f=[-1]*n; used=set()
    def rec(k):
        if k==n:
            yield tuple(f); return
        i=order[k]; target={f[j] for j in p['lo'][i]}
        for j in by[hp[i]]:
            if j in used or q['lo'][j]!=target: continue
            if marked and i in p['marks'] and q['marks'].get(j)!=f[p['marks'][i]]: continue
            f[i]=j;used.add(j)
            yield from rec(k+1)
            used.remove(j);f[i]=-1
    yield from rec(0)

def good(p,f): return all(p['marks'].get(f[v])==f[a] for v,a in p['marks'].items())
def isauto(p,f):
    return len(set(f))==len(f) and all({f[j] for j in L}==p['lo'][f[i]] for i,L in enumerate(p['lo']))

def audit_type(p):
    n=len(p['lo']); stats=Counter(); bad=[]
    for v,(center,outer,ks) in p['details'].items():
        stats['marked_elements']+=1
        assert len(p['down'][v])==11 and len(outer)==3
        assert sorted(len(p['lo'][z]) for z in p['down'][v] if p['ranks'][z]==2)==[1,2,2,2,3]
        atoms=set(outer)|{center}
        shields=[]
        for s in range(n):
            if p['ranks'][s]!=3: continue
            ds=p['down'][s]
            ats={a for a in ds if p['ranks'][a]==1}
            deg=sorted(len(p['lo'][z]) for z in ds if p['ranks'][z]==2)
            if ats==atoms and deg==[2,2,2,2,3]:
                co=[z for z in ds if p['ranks'][z]==2]
                rare=[a for a in ats if sum(a in p['down'][z] for z in co)==2]
                assert rare==[p['marks'][v]]
                shields.append(s)
        stats['shielded_marks']+=bool(shields)
        c_and_pair=[]
        for ff in p['fibers'][v]:
            for g in ff:
                if len(g)==3 and len(set(g))==1:
                    pair=next(h for h in ff if len(h)==2)
                    c_and_pair.append((g[0],pair))
        assert len(c_and_pair)==1
        c,pair=c_and_pair[0]
        assert bool(shields)==((tuple(sorted((c,c)+pair)),) in set(p['ds']))
        outside=set(range(n))-set(p['down'][v])
        for a in outer:
            for b in outer:
                if a>=b: continue
                f=list(range(n));f[a],f[b]=b,a;f[ks[a]],f[ks[b]]=ks[b],ks[a]
                ua={z for z in outside if a in p['down'][z]};ub={z for z in outside if b in p['down'][z]}
                uka={z for z in outside if ks[a] in p['down'][z]};ukb={z for z in outside if ks[b] in p['down'][z]}
                assert isauto(p,f)==(ua==ub and uka==ukb)
                stats['four_point_criterion_tests']+=1
                if a==p['marks'][v] or b==p['marks'][v]:
                    stats['bare_mark_swaps']+=isauto(p,f)
    autos=list(maps(p,p)); stats['automorphisms']=len(autos)
    non=[f for f in autos if not good(p,f)]
    stats['non_mark_preserving']=len(non)
    if non:
        f=min(non,key=lambda f:sum(i!=j for i,j in enumerate(f)))
        atom_moves=[i for i,j in enumerate(f) if i!=j and p['ranks'][i]==1]
        stats['min_support']=sum(i!=j for i,j in enumerate(f))
        stats['min_atom_moves']=len(atom_moves)
        stats['min_fixes_all_marked_tops']=int(all(f[v]==v for v in p['marks']))
    return stats

def run(paths):
    total=Counter(); groups=defaultdict(list); examples=[]; dist=Counter();start=time.monotonic()
    for path in paths:
        ts=pickle.load(open(path,'rb'));total['types']+=len(ts)
        for t in ts:
            p=build(t)
            if not p['marks']: continue
            total['marked_types']+=1
            s=audit_type(p); total.update({k:v for k,v in s.items() if not k.startswith('min_')})
            key=(len(p['lo']),tuple(sorted(colors(p))))
            groups[key].append(p)
            if s['non_mark_preserving']: dist[(s['min_support'],s['min_atom_moves'],s['min_fixes_all_marked_tops'])]+=1
    classes=[];nonclasses=[]
    for bucket in groups.values():
        reps=[]
        for p in bucket:
            for q in reps:
                f=next(maps(p,q),None)
                if f is not None:
                    assert next(maps(p,q,True),None) is not None
                    total['marked_alignment_comparisons']+=1
                    break
            else:
                reps.append(p)
                non=any(not good(p,f) for f in maps(p,p))
                if non: nonclasses.append(p['t'])
        classes.extend(reps)
    total['marked_interval_classes']=len(classes);total['non_mark_preserving_classes']=len(nonclasses)
    result={'counts':dict(total),'minimum_support_distribution_by_type':[[list(k),v] for k,v in sorted(dist.items())], 'seconds':time.monotonic()-start}
    with open('out/audit.json','w') as f: json.dump(result,f,indent=2)
    pickle.dump(classes,open('out/marked_classes.pkl','wb'))
    pickle.dump(nonclasses,open('out/nonmark_types.pkl','wb'))
    print(json.dumps(result,indent=2),flush=True)

if __name__=='__main__': run(sys.argv[1:])
