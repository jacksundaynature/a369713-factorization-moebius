from attack import *

def run(vmax,nmin,nmax,rmax):
    start=time.monotonic(); counts=Counter(); buckets=defaultdict(list)
    for n in range(nmin,nmax+1):
        for w in combinations_with_replacement(range(1,vmax+1),n):
            counts['W']+=1;tops=defaultdict(list)
            for part in partitions(w):
                if all(len(g)>=2 for g in part):
                    y=value(part)
                    if not(set(w)&set(y)) and n-len(y)<=rmax:tops[y].append(part)
            for y,rs in tops.items():
                if len(rs)<2:continue
                if any(sum(g) in w for a in {g for r in rs for g in r} for g in subbags(a,2)):continue
                p=interval(w,y,rs,cap=20000)
                if p is None:counts['cap_skip']+=1;continue
                counts['intervals']+=1;p['resolution']=resolution_signature(p);key=signature(p)
                for q in buckets[key]:
                    counts['iso_tests']+=1;mp=iso(p,q)
                    if mp is not None:
                        counts['isomorphic_to_representative']+=1
                        if p['resolution']!=q['resolution']:
                            result={'p':{'w':w,'y':y,'inv':p['inv']},'q':{'w':q['w'],'y':q['y'],'inv':q['inv']},'map':mp}
                            print('COUNTEREXAMPLE',json.dumps(result),flush=True)
                            with open('enriched_counterexample.json','w') as f:json.dump(result,f)
                            return
                        break
                else:
                    buckets[key].append(light(p));counts['classes']+=1
            if counts['W']%250==0:print('progress',dict(counts),'seconds',round(time.monotonic()-start,2),flush=True)
        print('completed_n',n,dict(counts),flush=True)
    print('FINAL',json.dumps({'counts':dict(counts),'seconds':time.monotonic()-start,'rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}),flush=True)
run(*map(int,sys.argv[1:]))
