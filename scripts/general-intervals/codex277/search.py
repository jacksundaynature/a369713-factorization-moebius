"""Structured numerical search. Every surviving different-invariant pair is tested."""
import argparse,json,random,time,signal,resource
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,product
from math import gcd
from functools import reduce
from engine import Pair,Limit,isomorphism,sub

def guard():
    signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')))
    signal.alarm(1140)
    # Priority/resource-limit changes are unavailable; use explicit object caps.
    pass

SEEDS={
 '9.8':((38,38,40,43,70,76,77,114,116,116,116,118,119,155),(154,194,234,306,348)),
 '9.16':((10,11,40,40,40,42)+(119,)*4+(160,160,198)+(317,)*3+(504,505),(476,518,596,596,951)),
 '26':((56,)*2+(59,116)+(166,)*3+(236,)*2+(285,287)+(462,)*2+(802,)*4+(908,)*2+(1026,)*4+(1477,1714,1826),(1828,2405,2572,2743,3364,3986)),
 '27':((376,)*3+(636,)+(1678,)*2+(2127,)+(3344,)*2+(3346,)+(3551,)*2+(7572,)+(8166,)*4+(9230,)*2+(9432,)*4+(10698,11750,12546,17562),(17598,24288,28049,28672,31026,43730)),
 '30':((376,)*3+(636,)*2+(1678,)*2+(2127,2520)+(3344,)*2+(3346,)+(3551,)*2+(5028,5034,7572)+(8166,)*4+(9230,)*3+(9432,)*4+(12546,17562),(17598,24288,28049,28672,31026,43730))}

def normalized(w,y):
    d=reduce(gcd,w);return tuple(sorted(x//d for x in w)),tuple(sorted(x//d for x in y))

def scan(inputs,label,cap=12000):
    counts=Counter(); buckets=defaultdict(list); seen=set(); records=[]; failures=[]; c3examples=[]
    t=time.monotonic()
    for name,w,y in inputs:
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > (2*1024**3 if __import__('sys').platform=='darwin' else 2*1024**2):
            raise MemoryError('2 GiB RSS stop')
        counts['generated']+=1
        w,y=normalized(w,y)
        if (w,y) in seen: counts['duplicates']+=1;continue
        seen.add((w,y)); counts['unique']+=1
        p=Pair(w,y)
        if not p.reduced or not p.sumfree: counts['not_reduced_sumfree']+=1;continue
        counts['valid']+=1;rho=len(p.realizations)
        counts['rho_ge_3']+=rho>=3
        counts['blocks_ge_11_rho_ge_3']+=len(w)>=11 and rho>=3
        for g in p.candidates():
            c1,c2,c3=p.conditions(g)
            if c1 and c2:
                counts['C1_C2']+=1
                if not c3:
                    counts['C3_fail']+=1
                    counts['C3_fail_rho_ge_3']+=rho>=3
                    c3examples.append(dict(name=name,w=w,y=y,g=g,rho=rho,new_rho=len(p.replace(g).realizations)))
        try:
            pos=p.poset(cap)
            fp=p.fiber_profile()
        except Limit as ex:
            counts['size_cap']+=1;continue
        counts['full_posets']+=1
        inv=(rho,len(p.families()),fp)
        rec=dict(name=name,w=w,y=y,rho=rho,profile=pos.profile,D=len(p.families()),fibers=fp)
        records.append(rec)
        key=pos.profile
        for other,oq,oi in buckets[key]:
            if inv==oi:continue
            counts['equal_profile_different_diagram_invariant_pairs']+=1
            if oq is None: oq=Pair(other['w'],other['y']).poset(cap)
            mp=isomorphism(pos,oq)
            counts['actual_isomorphism_tests']+=1
            if mp is not None:
                counts['hits']+=1
                failures.append((rec,other,mp))
                print('HIT',json.dumps(failures[-1]),flush=True)
        buckets[key].append((rec,None,inv))
        if counts['valid']%100==0:
            from engine import partitions,subsets
            partitions.cache_clear();subsets.cache_clear()
        if counts['valid']%100==0: print('PROGRESS',label,dict(counts),flush=True)
    result=dict(label=label,counts=dict(counts),elapsed_seconds=round(time.monotonic()-t,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,records=records,c3examples=c3examples,hits=failures)
    with open(label+'.json','w') as f:json.dump(result,f)
    print('RESULT',json.dumps({k:v for k,v in result.items() if k not in ('records','c3examples','hits')}),flush=True)
    print('C3_EXAMPLES',json.dumps(c3examples[:5]),flush=True)
    return result

def mutations(seed=277,attempts=500):
    rng=random.Random(seed)
    base=Pair(*SEEDS['9.8']);r=base.realizations[0]
    yield '9.8',base.w,base.y
    q=base.replace((116,)*3);yield '9.8-replaced',q.w,q.y
    for divisor in range(2,31):
        for offset in (0,1,5,15,40):
            mp={v:max(1,v//divisor)+offset for v in set(base.w)}
            rr=tuple(tuple(mp[v] for v in c) for c in r)
            w=tuple(v for c in rr for v in c);y=tuple(map(sum,rr))
            yield f'floor-{divisor}-{offset}',w,y
            g=(mp[116],)*3
            p=Pair(w,y);qq=p.replace(g);yield f'floor-split-{divisor}-{offset}',qq.w,qq.y
    # One allowed merge inside a realization class of Example 9.8, never Example 9.20.
    for j,c in enumerate(r):
        if c==(116,)*3:continue
        for a,b in combinations(range(len(c)),2):
            cc=tuple(c[k] for k in range(len(c)) if k not in (a,b))+(c[a]+c[b],)
            rr=r[:j]+(cc,)+r[j+1:]
            w=tuple(v for z in rr for v in z)
            if len(cc)<2:continue
            p=Pair(w,base.y);yield f'merge98-{j}-{a}-{b}',p.w,p.y
            qq=p.replace((116,)*3);yield f'merge98-split-{j}-{a}-{b}',qq.w,qq.y
    for it in range(attempts):
        n=rng.randint(11,16); d=rng.randint(3,6)
        vals=sorted(rng.sample(range(10,31),d))
        w=tuple(rng.choice(vals) for _ in range(n))
        ww=list(w);rng.shuffle(ww)
        k=rng.randint((n+3)//4,n//2)
        sizes=[2]*k
        for _ in range(n-2*k): sizes[rng.randrange(k)]+=1
        rr=[];i=0
        for s in sizes:rr.append(tuple(sorted(ww[i:i+s])));i+=s
        y=tuple(map(sum,rr))
        yield f'random-{it}',w,y
        for g in rr:
            from engine import shape
            if shape(g) is not None:
                qq=Pair(w,y).replace(g);yield f'random-split-{it}-{g}',qq.w,qq.y

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['mutate','seeds']);ap.add_argument('--attempts',type=int,default=500);ap.add_argument('--seed',type=int,default=277);ap.add_argument('--cap',type=int,default=12000);a=ap.parse_args()
    guard()
    if a.mode=='mutate':scan(mutations(a.seed,a.attempts),f'mutations-{a.seed}-{a.attempts}',a.cap)
    else:
        for name,(w,y) in SEEDS.items():
            p=Pair(w,y)
            print('SEED',name,'blocks',len(w),'rho',len(p.realizations),'sumfree',p.sumfree,flush=True)
            print('CANDIDATES',[(g,p.conditions(g)) for g in p.candidates()],flush=True)
