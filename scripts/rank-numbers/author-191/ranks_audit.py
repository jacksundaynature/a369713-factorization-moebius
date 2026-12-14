"""Independently audit exact rank files and direct Euler-product coefficients."""
import json,sys,collections,itertools,math

def direct(shape):
    # A monomial dictionary, truncated coordinatewise, implements one geometric
    # factor for every nonzero block vector. Ascending degree permits repeats.
    shape=tuple(shape); n=sum(shape); zero=(0,)*len(shape)
    states=list(itertools.product(*(range(x+1) for x in shape)))
    states.sort(key=sum)
    p={s:[0]*(n+1) for s in states};p[zero][0]=1
    for v in states[1:]:
        for u in states:
            if all(x>=y for x,y in zip(u,v)):
                prev=tuple(x-y for x,y in zip(u,v))
                a,b=p[u],p[prev]
                for k in range(1,sum(u)+1):a[k]+=b[k-1]
    return p[shape][1:]

def audit(path,direct_limit=0):
    counts=collections.defaultdict(lambda:collections.Counter());allbad=[];checked=0;maxentry=0;data={}
    with open(path) as f:
        for line in f:
            try:r=json.loads(line)
            except json.JSONDecodeError:break
            sh=tuple(r['shape']);w=list(map(int,r['ranks']));n=sum(sh);d=len(sh)
            assert len(w)==n and w[0]==w[-1]==1
            bad=[k for k in range(2,n) if w[k-1]**2<w[k-2]*w[k]]
            down=False;uni=True
            for a,b in zip(w,w[1:]):
                if a>b:down=True
                if down and a<b:uni=False
            for group in [('n',n),('colors',d),('all',0)]:
                c=counts[group];c['shapes']+=1;c['lc_failed_shapes']+=bool(bad);c['lc_failed_positions']+=len(bad);c['unimodal_failed_shapes']+=not uni
            if bad or not uni:allbad.append({'shape':sh,'ranks':w,'lc_failed_positions':bad,'unimodal':uni})
            if n<=direct_limit:
                assert direct(sh)==w,(sh,w,direct(sh));checked+=1
            maxentry=max(maxentry,max(w));data[sh]=w
    stem=path.removesuffix('.jsonl')
    with open(stem+'_audited_failures.jsonl','w') as f:
        for r in allbad:f.write(json.dumps(r)+'\n')
    out={'source':path,'counts':{f'{k}:{v}':dict(c) for (k,v),c in counts.items()},'direct_product_crosschecks':checked,'maximum_rank_number':str(maxentry),'first_lc_failure':next((r for r in allbad if r['lc_failed_positions']),None),'first_multicolor_lc_failure':next((r for r in allbad if len(r['shape'])>1 and r['lc_failed_positions']),None),'first_threecolor_lc_failure':next((r for r in allbad if len(r['shape'])>2 and r['lc_failed_positions']),None)}
    with open(stem+'_audit.json','w') as f:json.dump(out,f,indent=2)
    print(json.dumps({k:v for k,v in out.items() if k!='counts'},indent=2));print(out['counts']['all:0'])
    print({k:v for k,v in out['counts'].items() if k.startswith('colors:') and v['lc_failed_shapes']})
    return data
if __name__=='__main__':audit(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 0)
