from attack import *
import random

def run(samples):
    rng=random.Random(276);counts=Counter();buckets=defaultdict(list);seen=set();start=time.monotonic();rangeinfo=Counter()
    for t in range(samples):
        n=rng.randrange(8,13);w=tuple(sorted(rng.randrange(11,21) for _ in range(n)))
        shuffled=list(w);rng.shuffle(shuffled)
        shape=([3,3]+[2]*((n-6)//2)) if n%2==0 else ([3]+[2]*((n-3)//2))
        groups=[];off=0
        for size in shape:groups.append(tuple(sorted(shuffled[off:off+size])));off+=size
        assert off==n
        y=value(groups);counts['draws']+=1
        if (w,y) in seen:counts['duplicates']+=1;continue
        seen.add((w,y));rs=realize(w,y);counts['distinct_pairs']+=1
        p=interval(w,y,rs,cap=6000)
        if p is None:counts['raw_cap_skips']+=1;continue
        if len(p['zs'])>2500:counts['poset_cap_skips']+=1;continue
        assert all(sum(g) not in w for g in group_set(rs))
        counts['tested']+=1;rangeinfo[(n,len(rs))]+=1
        p['resolution']=resolution_signature(p);key=signature(p)
        for q in buckets[key]:
            counts['iso_tests']+=1;mp=iso(p,q)
            if mp is not None:
                counts['isomorphic_to_representative']+=1
                if p['resolution']!=q['resolution']:
                    result={'p':{'w':w,'y':y,'invariant':p['inv']},'q':{'w':q['w'],'y':q['y'],'invariant':q['inv']},'map':mp}
                    print('COUNTEREXAMPLE',json.dumps(result),flush=True)
                    with open('random_counterexample.json','w') as f:json.dump(result,f)
                    return
                break
        else:counts['classes']+=1;buckets[key].append(light(p))
        if t%50==0:print('progress',dict(counts),'seconds',round(time.monotonic()-start,2),flush=True)
    print('FINAL',json.dumps({'counts':dict(counts),'blocks_profile':dict(Counter({n:sum(v for (nn,r),v in rangeinfo.items() if nn==n) for n in range(8,13)})),'max_realizations':max(r for n,r in rangeinfo),'seconds':time.monotonic()-start,'rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}),flush=True)
run(int(sys.argv[1]))
