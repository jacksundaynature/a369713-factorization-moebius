from attack import *
from examples import c12, replace_many

def run(vmax,nmin,nmax,rmax):
    count=Counter(); start=time.monotonic(); witnesses={}
    for n in range(nmin,nmax+1):
        for w in combinations_with_replacement(range(1,vmax+1),n):
            count['W']+=1;tops=defaultdict(list)
            for part in partitions(w):
                if all(len(g)>=2 for g in part):
                    y=value(part)
                    if not(set(w)&set(y)) and n-len(y)<=rmax:tops[y].append(part)
            for y,rs in tops.items():
                ms=group_set(rs)
                if any(sum(g) in w for g in ms):continue
                candidates=[]
                for u in set(w):
                    for k in (3,4):
                        if w.count(u)<k:continue
                        for v in [None]+sorted(set(w)-{u}):
                            if k*u+(v or 0) in y:candidates.append((u,k,v))
                if not candidates:continue
                p=interval(w,y,rs)
                for g in candidates:
                    count['formal_candidates']+=1
                    c1,c2=c12(rs,ms,g);ww,yy=replace_many(w,y,[g],1);rr=realize(ww,yy)
                    if not rr:count['empty_target']+=1;continue
                    mm=group_set(rr)
                    if set(ww)&set(yy) or any(sum(a) in ww for a in mm):count['non_sumfree_or_nonreduced_target']+=1;continue
                    q=interval(ww,yy,rr);count['valid_pairs']+=1
                    label=('C1' if c1 else 'notC1')+'_'+('C2' if c2 else 'notC2')
                    count['valid_'+label]+=1
                    mp=iso(p,q);count['actual_iso_tests']+=1
                    if mp is not None:
                        count['iso_'+label]+=1
                        vi=len(p['fams'])==len(p['zs'])
                        count['iso_value_injective_'+label if vi else 'iso_non_value_injective_'+label]+=1
                        if not vi and 'nonVI_'+label not in witnesses:witnesses['nonVI_'+label]={'w':w,'y':y,'group':g,'elements':len(p['zs']),'realizations':[len(rs),len(rr)]}
                        if label not in witnesses:witnesses[label]={'w':w,'y':y,'group':g,'elements':len(p['zs']),'realizations':[len(rs),len(rr)]}
                        if p['inv']!=q['inv'] or resolution_signature(p)!=resolution_signature(q):
                            result={'w':w,'y':y,'target_w':ww,'target_y':yy,'group':g,'source_inv':p['inv'],'target_inv':q['inv'],'map':mp}
                            print('COUNTEREXAMPLE',json.dumps(result),flush=True)
                            with open('mutation_counterexample.json','w') as f:json.dump(result,f)
                            return
        print('completed_n',n,dict(count),flush=True)
    print('condition_matrix',json.dumps({lab:{'valid':count['valid_'+lab],'isomorphic':count['iso_'+lab],'value_injective_isomorphic':count['iso_value_injective_'+lab],'non_value_injective_isomorphic':count['iso_non_value_injective_'+lab]} for lab in ('C1_C2','C1_notC2','notC1_C2','notC1_notC2')}),flush=True)
    print('witnesses',json.dumps(witnesses),flush=True)
    print('FINAL',json.dumps({'counts':dict(count),'seconds':time.monotonic()-start,'rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}),flush=True)
run(*map(int,sys.argv[1:]))
