"""Test elementary edge-label rules. A failure is NOT non-EL-shellability.
Rules are signed lexicographic permutations of merge size, smaller/larger
block size, and source rank. Weak and strict rising conventions are tested.
"""
import itertools,json
from collections import Counter
from rao_search import build

def test(p,c,labels,strict):
    n=len(p)
    # For every lower endpoint, count rising paths, retaining the last label.
    for lo in range(n):
        states=[{} for _ in p];states[lo][None]=(1,())
        least=[None]*n;least[lo]=()
        for x in range(lo,n):
            for y in c[x]:
                lab=labels[x,y]
                if least[x] is not None:
                    word=least[x]+(lab,)
                    if least[y] is None or word<least[y]:least[y]=word
                count=0;word=None
                for prev,(num,path) in states[x].items():
                    if prev is None or (prev<lab if strict else prev<=lab):
                        count+=num;word=path+(lab,)
                if count:
                    old=states[y].get(lab,(0,()))
                    states[y][lab]=(min(2,old[0]+count),word)
        for hi in range(lo+1,n):
            if least[hi] is None:continue
            if sum(num for num,path in states[hi].values())!=1:return (lo,hi,'rising_count')
            path=next(path for num,path in states[hi].values() if num)
            if path!=least[hi]:return (lo,hi,'lex_first')
    return None

allout=[]
for shape in [(11,),(12,),(13,),(14,),(7,3),(3,3,2)]:
    p,c,u=build(shape);features={}
    for x,cc in enumerate(c):
        for y in cc:
            removed=Counter(p[x])-Counter(p[y]);pair=list(removed.elements())
            assert len(pair)==2
            a,b=sorted(map(sum,pair));features[x,y]=(a+b,a,b,sum(shape)-len(p[x]))
    tested=0;found=[];examples=[]
    for order in itertools.permutations(range(4)):
        for signs in itertools.product([-1,1],repeat=4):
            labels={e:tuple(signs[j]*f[j] for j in order) for e,f in features.items()}
            for strict in [False,True]:
                bad=test(p,c,labels,strict);tested+=1
                if bad is None:found.append({'order':order,'signs':signs,'strict':strict})
                elif len(examples)<2:examples.append({'order':order,'signs':signs,'strict':strict,'failure':bad})
    out={'shape':shape,'tested':tested,'successes':found,'sample_failures':examples}
    allout.append(out);print(json.dumps(out),flush=True)
json.dump(allout,open('el_rule_trials.json','w'),indent=2)
