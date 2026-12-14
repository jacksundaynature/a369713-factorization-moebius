"""Reproduce only the explicitly described 384 signed size/rank rule family."""
import functools
import itertools
import json
import time
from collections import Counter
from independent import Poset, ROOT, bits


def run(shape):
    start=time.monotonic()
    p=Poset(shape)
    features={}
    for u in range(len(p.nodes)):
        for v in bits(p.covers[u]):
            removed=list((Counter(p.nodes[u])-Counter(p.nodes[v])).elements())
            added=list((Counter(p.nodes[v])-Counter(p.nodes[u])).elements())
            assert len(removed)==2 and len(added)==1
            a,b=sorted(map(sum,removed))
            features[u,v]=(a+b,a,b,p.rank[u])
    intervals=sorted((p.rank[v]-p.rank[u],u,v) for u in range(len(p.nodes)) for v in bits(p.up[u]) if p.rank[v]-p.rank[u]>=2)
    failures=[]
    for perm in itertools.permutations(range(4)):
        for signs in itertools.product((-1,1),repeat=4):
            label={edge:tuple(signs[i]*f[perm[i]] for i in range(4)) for edge,f in features.items()}
            for strict in (False,True):
                witness=None
                for rank,u,v in intervals:
                    @functools.lru_cache(None)
                    def rising(x,last):
                        if x==v:
                            return 1,()
                        count=0
                        path=None
                        for y in bits(p.covers[x]&p.down[v]):
                            current=label[x,y]
                            if last is not None and not (last<current if strict else last<=current):
                                continue
                            n,tail=rising(y,current)
                            if n and path is None:
                                path=(current,)+tail
                            count+=n
                            if count>=2:
                                return 2,path
                        return count,path
                    count,path=rising(u,None)
                    if count!=1:
                        witness={'u':u,'v':v,'rank':rank,'reason':'rising_count','count_capped_at_2':count}
                        break
                    @functools.lru_cache(None)
                    def minimum(x):
                        if x==v:
                            return ()
                        return min((label[x,y],)+minimum(y) for y in bits(p.covers[x]&p.down[v]))
                    if path!=minimum(u):
                        witness={'u':u,'v':v,'rank':rank,'reason':'not_lex_first'}
                        break
                assert witness is not None, (shape,perm,signs,strict)
                failures.append({'permutation':perm,'signs':signs,'strict':strict,**witness})
    result={'shape':shape,'tests':len(failures),'max_witness_rank':max(f['rank'] for f in failures),
            'failures':failures,'seconds':time.monotonic()-start}
    (ROOT/('el_'+'_'.join(map(str,shape))+'.json')).write_text(json.dumps(result,indent=2))
    print(json.dumps({k:v for k,v in result.items() if k!='failures'}),flush=True)


if __name__=='__main__':
    for shape in [(11,),(12,),(13,),(14,),(7,3),(3,3,2)]:
        run(shape)
