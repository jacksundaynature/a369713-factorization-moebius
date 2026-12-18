"""Exact poset classes and a forest of certified moves for the rank-four census."""
import sys,os,json,time,signal,resource,glob
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'prev'))
from engine import Pair,Poset,isomorphism,sub,partitions
from relations import decorated,normal_form,DSU
from rank4_enum import signature
from collections import Counter,defaultdict
from itertools import combinations,product

def freeze(x):return tuple(map(freeze,x)) if isinstance(x,list) else x

def splits(p):
    """All P1/P2 binary splittings, from class subfamilies of one realization."""
    r=p.realizations[0];done=set()
    for k in range(1,len(r)):
        for inds in combinations(range(len(r)),k):
            w1=tuple(sorted(v for j in inds for v in r[j]));y1=tuple(sorted(sum(r[j]) for j in inds))
            w2=sub(p.w,w1);y2=sub(p.y,y1)
            key=tuple(sorted(((w1,y1),(w2,y2))))
            if key in done:continue
            done.add(key)
            good=True
            for rr in p.realizations:
                if not any(tuple(sorted(sum(rr[j]) for j in js))==y1 and tuple(sorted(v for j in js for v in rr[j]))==w1 for js in combinations(range(len(rr)),len(y1))):
                    good=False;break
            if not good:continue
            a=Pair(w1,y1);b=Pair(w2,y2)
            if len(a.poset().nodes)*len(b.poset().nodes)!=len(p.poset().nodes):continue
            assert 1<=a.rank<=3 and 1<=b.rank<=3
            yield a,b

def diagram(p):
    pos=p.poset();fs=sorted(p.families(),key=lambda f:(sum(len(g)-1 for g in f),f));ix={f:i for i,f in enumerate(fs)}
    n=len(pos.nodes);nodes=list(pos.nodes)+[('d',f) for f in fs]
    down=[set(ds) for ds in pos.down]+[set() for f in fs]
    ranks=list(pos.ranks)+[sum(len(g)-1 for g in f) for f in fs]
    colors=[0]*n+[1]*len(fs)
    for i,f in enumerate(fs):
        for j,g in enumerate(f):
            for part in partitions(g):
                if len(part)!=2:continue
                h=tuple(sorted(f[:j]+f[j+1:]+tuple(a for a in part if len(a)>1)))
                down[n+i].add(n+ix[h])
    pidx={z:i for i,z in enumerate(pos.nodes)}
    for i,f in enumerate(fs):
        nodes.append(('map',i));down.append({n+i,pidx[p.evaluate(f)]});ranks.append(5);colors.append(2)
    return Poset(nodes,down,ranks,colors)

def main():
    t=time.monotonic();raw=[];seen=set();sources=[]
    for path in sorted(glob.glob('enum-*-*.json')):
        data=json.load(open(path));sources.append({k:v for k,v in data.items() if k!='records'})
        for rec in data['records']:
            k=freeze(rec['key'])
            if k not in seen:seen.add(k);raw.append(rec)
    ps=[Pair(r['w'],r['y']) for r in raw];poses=[p.poset() for p in ps]
    print('LOADED',len(ps),flush=True)
    buckets=defaultdict(list);classes=[];iso=[];counts=Counter();dsu=DSU(len(ps));edges=[]
    def join(i,j,kind,extra=None):
        if dsu.find(i)!=dsu.find(j):dsu.join(i,j);edges.append((i,j,kind,extra));counts['edges_'+kind]+=1
    for i,p in enumerate(ps):
        cl=None
        for j,c in buckets[poses[i].profile]:
            counts['iso_tests']+=1
            if isomorphism(poses[i],poses[j]) is not None:cl=c;break
        if cl is None:
            cl=len(classes);classes.append([]);buckets[poses[i].profile].append((i,cl))
        classes[cl].append(i);iso.append(cl)
    print('ISO',len(classes),dict(counts),flush=True)
    decs={};nfs={}
    def dec(i):
        if i not in decs:decs[i]=decorated(ps[i])
        return decs[i]
    injective=[len(p.families())==len(poses[i].nodes) for i,p in enumerate(ps)]
    for ids in classes:
        reps=[]
        for i in ids:
            hit=False
            for j in reps:
                counts['glue_tests']+=1
                if isomorphism(dec(i),dec(j)) is not None:
                    join(i,j,'i');hit=True;break
            if not hit:reps.append(i)
        vi=[i for i in reps if injective[i]]
        for i,j in zip(vi,vi[1:]):
            if i not in nfs:nfs[i]=decorated(normal_form(ps[i]))
            if j not in nfs:nfs[j]=decorated(normal_form(ps[j]))
            counts['nf_tests']+=1
            assert isomorphism(nfs[i],nfs[j]) is not None,(i,j,'NF failure')
            join(i,j,'iv-i-iv')
    print('AFTER_LOCAL_NORMAL',len({dsu.find(i) for i in range(len(ps))}),dict(counts),flush=True)
    # Direct replacement endpoints are identified by their full finite data.
    keyindex={freeze(r['key']):i for i,r in enumerate(raw)}
    for i,p in enumerate(ps):
        for g in p.candidates():
            cond=p.conditions(g);counts['replacement_candidates']+=1
            if not all(cond):continue
            counts['legal_replacements']+=1
            assert injective[i], ('noninjective separated group', i, g)
            q=p.replace(g);j=keyindex.get(signature(q))
            assert j is not None,('missing replacement endpoint',i,g,signature(q))
            assert iso[i]==iso[j]
            join(i,j,'ii',g)
    print('AFTER_REPLACEMENTS',len({dsu.find(i) for i in range(len(ps))}),dict(counts),flush=True)
    factor_buckets=defaultdict(list);factor_reps=[]
    def fclass(p):
        po=p.poset()
        for j in factor_buckets[po.profile]:
            if isomorphism(po,factor_reps[j].poset()) is not None:return j
        j=len(factor_reps);factor_reps.append(p);factor_buckets[po.profile].append(j);return j
    split_keys={};all_splits=[]
    for i,p in enumerate(ps):
        for a,b in splits(p):
            counts['legal_splittings']+=1
            key=tuple(sorted((fclass(a),fclass(b))))
            all_splits.append((i,key))
            if key in split_keys:
                j=split_keys[key];assert iso[i]==iso[j];join(i,j,'iii-rank3-iii',key)
            else:split_keys[key]=i
    print('AFTER_SPLITTINGS',len({dsu.find(i) for i in range(len(ps))}),dict(counts),flush=True)
    unresolved=[]
    for c,ids in enumerate(classes):
        cr={}
        for i in ids:cr.setdefault(dsu.find(i),i)
        if len(cr)>1:
            reps=list(cr.values());dg=[diagram(ps[i]) for i in reps]
            checks=[]
            for a,b in combinations(range(len(reps)),2):
                checks.append((reps[a],reps[b],isomorphism(dg[a],dg[b]) is not None))
            unresolved.append(dict(iso=c,all_members=ids,component_reps=reps,diagram_tests=checks))
    for i,r in enumerate(raw):
        p=ps[i];r.update(iso=iso[i],component=dsu.find(i),rho=len(p.realizations),profile=p.poset().profile,D=len(p.families()),injective=injective[i],fiber_profile=p.fiber_profile())
    table=[]
    for n in range(5,9):
        ids=[i for i,p in enumerate(ps) if len(p.w)==n]
        table.append(dict(n=n,presentations=len(ids),noninjective=sum(not injective[i] for i in ids),iso_classes=len({iso[i] for i in ids}),components=len({dsu.find(i) for i in ids})))
    out=dict(sources=sources,table=table,counts=dict(counts),iso_classes=len(classes),components=len({dsu.find(i) for i in range(len(ps))}),unresolved=unresolved,records=raw,edges=edges,splits=all_splits,factors=[dict(w=p.w,y=p.y,rank=p.rank) for p in factor_reps],elapsed=round(time.monotonic()-t,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with open('rank4-census.json','w') as f:json.dump(out,f)
    print('RESULT',json.dumps({k:v for k,v in out.items() if k not in ('records','edges','splits','factors','sources')}),flush=True)
if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
    main()
