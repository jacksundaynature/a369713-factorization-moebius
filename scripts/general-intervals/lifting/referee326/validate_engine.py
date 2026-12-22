from verify_u import *
from test_intervals import fixed_isos

@lru_cache(None)
def packs(f,g):
    # Directly implement the map of occurrences into capacity multisets.
    if not f:return True
    if sum(map(len,f))>sum(map(len,g)):return False
    a=max(f,key=len); rest=list(f);rest.remove(a);rest=fam(rest)
    seen=set()
    for i,b in enumerate(g):
        if b in seen:continue
        seen.add(b)
        d=Counter(b);d.subtract(a)
        if min(d.values(),default=0)<0:continue
        remain=tuple(c for c,n in sorted(d.items()) for _ in range(n))
        if packs(rest,tuple(sorted(g[:i]+g[i+1:]+((remain,) if remain else ())))):return True
    return False

families=[]
for Q in ['aaaa','aaab','aabb','aabc','abcd']:
    for h in map(''.join,combinations_with_replacement('abcdef',2)):families.append(parse(Q+' '+h))
for s in ['abc abd','aa aaabc','aa bb aaabbb','aab abb aa','aab abb abc','aaaa aa aa','aaa aaa aa','aab aa aa aa','aab aab ab','aaaa aa aa aa','aaa aaa aaa','aab abb aa bb']:
    families.append(parse(s))
pairs=0
for R in families:
    dd=ideal(R)
    for f in dd:
        for g in dd:
            assert packs(f,g)==(f in ideal(g)),(R,f,g)
            pairs+=1
print(json.dumps({'packing_comparisons':pairs,'families':len(families)}))
# Positive controls ensure the search can find the changes that it excludes.
for y,x in [('aa bb','aa bb'),('aa aa','aa aa'),('aaa aa','aaa aa')]:
    r=check('positive-control',y,x);assert r['solutions']>0
# Rank-five literal counterexample to Lemma S without g != h.
R=parse('aaa aa bb bb');mp={}
for f in ideal(R):
    ap=fam(g for g in f if set(g)=={'a'});bp=fam(g for g in f if set(g)=={'b'})
    if ap==parse('aaa'):ap=parse('aa aa')
    elif ap==parse('aa aa'):ap=parse('aaa')
    mp[f]=fam(ap+bp)
assert set(mp.values())==set(ideal(R))
assert all(lc(mp[f])==frozenset(mp[t] for t in lc(f)) for f in ideal(R))
assert mp[parse('aa aa')]==parse('aaa')
print(json.dumps({'Lemma_S_counterexample':'aaa aa bb bb','rank':rank(R),'ideal_size':len(ideal(R)),'valid_automorphism':True}))
# All ordinary target-fixed isomorphisms for C4; compare the old counts separately.
for Q in ['aaaab','aaabb','aaabc']:
    R=parse('aa '+Q)
    cnt=sum(1 for _ in fixed_isos(ideal(R),ideal(R)))
    print(json.dumps({'C4_family':'aa '+Q,'ordinary_automorphisms':cnt}))
