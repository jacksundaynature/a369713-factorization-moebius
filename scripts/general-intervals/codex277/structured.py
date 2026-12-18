"""C3-sensitive structured families; low-rank filters then exact full-poset tests."""
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import lru_cache
import time,json,signal,resource
from engine import Pair,Limit,isomorphism
from search import SEEDS,normalized

@lru_cache(maxsize=20000)
def local_low(c,k):
    layers=[{tuple(sorted(c))}]
    for rr in range(k):
        nxt=set()
        for z in layers[-1]:
            for i,j in combinations(range(len(z)),2):
                nxt.add(tuple(sorted(z[:i]+z[i+1:j]+z[j+1:]+(z[i]+z[j],))))
        layers.append(nxt)
    return tuple(tuple(s) for s in layers)

def low_layers(realizations,k):
    out=[set() for _ in range(k+1)]
    for r in realizations:
        cur=[{()}]+[set() for _ in range(k)]
        for g in r:
            opts=local_low(g,k);nxt=[set() for _ in range(k+1)]
            for a in range(k+1):
                for b in range(k+1-a):
                    nxt[a+b].update(tuple(sorted(z+t)) for z in cur[a] for t in opts[b])
            cur=nxt
        for a in range(k+1):out[a].update(cur[a])
    return out

def cheap(p,k=2):return (p.rank,)+tuple(map(len,low_layers(p.realizations,k)))

def decorated_seed_inputs():
    # At B>31 the added rank-four, three-realization factor is forced apart.
    w0,y0=SEEDS['9.8'];gadget=tuple(range(11,19));top=(25,28,30,33)
    for b in range(1,41):
        w=w0+tuple(b*x for x in gadget);y=y0+tuple(b*x for x in top)
        yield f'9.8-x-rho3-scale-{b}',w,y
        p=Pair(w,y);q=p.replace((116,)*3)
        yield f'9.8-split-x-rho3-scale-{b}',q.w,q.y
    # Preserve every block count in 9.20 and its supplied variants: no minimization.
    # Take original and both single replacements. Floor maps deliberately add
    # or remove coincidences; the top is recomputed from a selected realization.
    for name in ('9.16','26','27','30'):
        w,y=SEEDS[name];p=Pair(w,y)
        yield name,w,y
        gs=p.candidates()
        for g in gs:
            q=p.replace(g);yield name+'-split-'+str(g[0]),q.w,q.y
        if len(gs)>=2:
            q=p.replace(gs[0]).replace(gs[1]);yield name+'-double',q.w,q.y
        if name=='9.16':divisors=(2,3,5,7,10,20)
        elif name=='26':divisors=(2,3,5,7,11,17,23)
        else:divisors=(2,5,11,23,47,97)
        r=p.realizations[0]
        for div in divisors:
            for offset in (0,10):
                mp={v:max(1,v//div)+offset for v in w}
                rr=tuple(tuple(mp[v] for v in c) for c in r)
                ww=tuple(v for c in rr for v in c);yy=tuple(map(sum,rr))
                yield f'{name}-floor-{div}-{offset}',ww,yy

def scan_structured(inputs,label='structured'):
    start=time.monotonic();counts=Counter();seen=set();buckets=defaultdict(list);records=[];tested=[];hits=[];c3=[]
    for name,w,y in inputs:
        counts['generated']+=1;w,y=normalized(w,y)
        if (w,y) in seen:counts['duplicate']+=1;continue
        seen.add((w,y));p=Pair(w,y);counts['unique']+=1
        if not p.reduced or not p.sumfree:counts['not_reduced_sumfree']+=1;continue
        counts['valid']+=1;rho=len(p.realizations);counts['rho_ge_3']+=rho>=3
        # C3 is tested from the full realizations, not from the low-rank filter.
        failures=[]
        for g in p.candidates():
            cs=p.conditions(g)
            if cs[:2]==(True,True):
                counts['C1_C2']+=1
                if not cs[2]:
                    counts['C3_fail']+=1;counts['C3_fail_rho_ge_3']+=rho>=3
                    failures.append(g);c3.append(dict(name=name,w=w,y=y,g=g,rho=rho,new_rho=len(p.replace(g).realizations)))
        key=cheap(p)
        rec=dict(name=name,w=w,y=y,rho=rho,cheap=key,C3_fail=failures)
        for other in buckets[key]:
            if rho==other['rho']:continue
            counts['equal_cheap_different_rho_pairs']+=1
            op=Pair(other['w'],other['y'])
            try:
                pp=p.poset(250000);oo=op.poset(250000)
                mp=isomorphism(pp,oo)
            except Limit as ex:
                counts['unresolved_cap_pairs']+=1;tested.append((name,other['name'],'CAP',str(ex)));continue
            counts['actual_isomorphism_tests']+=1;tested.append((name,other['name'],mp is not None,pp.profile,oo.profile))
            if mp is not None:hits.append((rec,other,mp));counts['hits']+=1
        buckets[key].append(rec);records.append(rec)
        local_low.cache_clear()
        print('ITEM',name,'n',len(w),'rho',rho,'cheap',key,'C3fail',len(failures),flush=True)
    result=dict(counts=dict(counts),records=records,c3examples=c3,tests=tested,hits=hits,elapsed_seconds=round(time.monotonic()-start,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with open(label+'.json','w') as f:json.dump(result,f)
    print('RESULT',json.dumps({k:v for k,v in result.items() if k not in ('records','c3examples','tests','hits')}),flush=True)

if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
    scan_structured(decorated_seed_inputs())
