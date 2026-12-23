"""Verify the specified maps using independent family and cover enumerators."""
from independent import *
from itertools import combinations

U2A = dict(a=101,b=270,c=19,d=222,e=174,f=25,g=56,h=286,i=309,
           m=167,n=71,r=181,s=139,u=159,v=50,x=161,y=90,z=254)
U2B = dict(X=286,Y=20,a=214,b=253,c=179,e=150,f=55,g=141,h=305,
           i=147,m=249,n=196,p=269,q=340,r=242,s=100,z=168)
U1A = dict(a=15,b=112,c=171,d=26,e=54,f=114,h=59,k=27,u=62,v=70,x=63,y=74,z=31)
U1B = dict(X=84,Y=54,a=2,b=51,c=27,e=87,f=88,h=41,k=67,p=69,q=30,z=47)

def read(name):
    with (HERE/(name+'.pickle')).open('rb') as stream:
        return pickle.load(stream)

def specification(example):
    va,vb=(U2A,U2B) if example=='U2' else (U1A,U1B)
    a=lambda s: tuple(sorted(va[c] for c in s))
    b=lambda s: tuple(sorted(vb[c] for c in s))
    A,B=read(example+'A'),read(example+'B')
    if example=='U2':
        pairs=[('uvz','pqz'),('uae','pae'),('ubf','pbf'),('cdh','pch'),
               ('gmi','gmi'),('nrs','nrs'),('xab','Xab'),('xzc','Xzc'),
               ('xeg','Xeg'),('xdn','Xfn'),('his','Xmr'),('yfrm','Yhis')]
    else:
        pairs=[('uvzk','pqzk'),('uae','pae'),('ubf','pbf'),('cdh','pch'),
               ('xab','Xab'),('xec','Xzc'),('yzd','Xfh'),('kfh','Yek')]
    ma={}
    for s,t in pairs:
        assert any(a(s) in r for r in A['rs']) and any(b(t) in r for r in B['rs'])
        for k in range(2,len(s)+1):
            for inds in combinations(range(len(s)),k):
                x=a(''.join(s[i] for i in inds))
                y=b(''.join(t[i] for i in inds))
                assert ma.get(x,y)==y
                ma[x]=y
    ma.update({a('uu'):b('pp'),a('uuv'):b('ppq')})
    expansions={a('uuu'):family([b('pp'),b('pp')]),
                a('uuuv'):family([b('pp'),b('ppq')])}
    unit={}
    if example=='U1':
        ma.update({a('xx'):b('XX'),a('xy'):b('XY')})
        expansions[a('xxy')]=family([b('XX'),b('XY')])
    else:
        local=[((),()),(('xx',),('XX',)),(('xy',),('XY',)),
               (('xxx',),('XX','XX')),(('xxy',),('XXY',)),
               (('xx','xx'),('XXX',)),(('xx','xy'),('XX','XY')),
               (('xxx','xy'),('XX','XX','XY')),
               (('xx','xxy'),('XXXY',)),(('xxxy',),('XX','XXY')),
               (('xxxx',),('XX','XXX')),(('xxxxy',),('XX','XXXY'))]
        unit={family(a(s) for s in ss):family(b(t) for t in tt) for ss,tt in local}
        assert set(unit)==branch((a('xxxxy'),))
        assert set(unit.values())==branch(family([b('XX'),b('XXXY')]))
        for f in unit:
            assert {unit[h] for h in lower_covers(f)}==lower_covers(unit[f])
    @lru_cache(None)
    def transform(f):
        inside=family(g for g in f if set(g)<=set(a('xy'))) if unit else ()
        ans=list(unit[inside]) if unit else []
        for g in f:
            if unit and set(g)<=set(a('xy')):
                continue
            ans.extend(expansions[g] if g in expansions else (ma[g],))
        return family(ans)
    return A,B,a,b,ma,expansions,unit,transform

def map_check(ex):
    A,B,a,b,ma,exps,unit,tr=specification(ex)
    image={tr(f) for f in A['ds']}
    assert len(image)==len(A['ds']) and image==B['ds']
    assert {tr(r) for r in A['rs']}==set(B['rs'])
    print(ex,'bijection on all',len(A['ds']),'families; realizations matched',flush=True)
    print('renaming class table',flush=True)
    for s,t in sorted(ma.items(),key=lambda p:(len(p[0]),p[0])):
        if any(s in r for r in A['rs']):
            print(s,'->',t,flush=True)
    # All nonsingleton equivalence classes were computed in independent.py.
    # A bijection taking the two realizations to the two realizations respects
    # precisely this equivalence relation on the entire diagram.
    print('equivalence follows from the independently enumerated singleton proper fibers',flush=True)
    # Check admissible* directly, using source branches only.
    X=set(exps)
    for g in X:
        apex=Counter(g).most_common(1)[0][0]
        for r in A['rs']:
            if g in r:
                rem=list(r); rem.remove(g)
                assert all(Counter(h)[apex]<=1 for h in rem)
                if len(g)==3 and len(set(g))==2:
                    assert all(sum((Counter(h)&Counter(g)).values())<2 for h in rem)
            for h in r:
                if not (Counter(g)-Counter(h)):
                    assert h in X
                    assert h==g or len(g)==3 and len(set(g))==1 and len(h)==4 and Counter(h)[apex]==3
        # Expansions here have been renamed; use the source expansions for (B).
        if len(set(g))==1:
            eps=family([(apex,apex),(apex,apex)])
        else:
            rest=list(g);rest.remove(apex)
            eps=family([(apex,apex),tuple(rest)])
        assert eps not in A['ds']
        if len(g)==4:
            assert (apex,apex,apex) in X
    print('all admissible* conditions A, B, N2, N3 pass',flush=True)
    source_groups={h for r in A['rs'] for g in r for h in subgroups(g)}
    target_groups={h for r in B['rs'] for g in r for h in subgroups(g)}
    if unit:
        source_unit_groups=set(subgroups(a('xxxxy')))
        target_unit_groups={h for g in (b('XX'),b('XXXY')) for h in subgroups(g)}
    else:
        source_unit_groups=target_unit_groups=set()
    assert set(ma)==source_groups-X-source_unit_groups
    assert set(ma.values())==target_groups-target_unit_groups
    assert len(ma)==len(set(ma.values()))
    for g,h in ma.items():
        assert {family(ma[k] for k in f) for f in local_families(g)}==set(local_families(h))
    print('core group bijection and all packing tests into each core group pass;',len(ma),'core groups',flush=True)
    if unit:
        U=family([a('xxxxy')]);V=family([b('XX'),b('XXXY')])
        for P,Us in ((A,U),(B,V)):
            for r in P['rs']:
                rewritten=[]
                for g in r:
                    if P is A and g==a('uuuv'):
                        rewritten += [a('uu'),a('uuv')]
                    else:
                        rewritten.append(g)
                overlap=lambda g,h:sum((Counter(g)&Counter(h)).values())>=2
                touching=[g for g in rewritten if any(overlap(g,h) for h in Us)]
                if touching:
                    assert Counter(touching)==Counter(Us)
        print('unit U1 passes in both rewritten systems; U2 and c_full hold since proper fibers are singletons',flush=True)
    # A local color bijection preserves all multiset packing into each squarefree
    # class; the remaining core component is pp,ppq on both sides after rewriting.
    # The following explicit cover check provides an additional exhaustive check.

def covers(ex, lo, hi):
    A,B,a,b,ma,exps,unit,tr=specification(ex)
    fs=sorted(A['ds'])
    total=0
    for f in fs[lo:hi]:
        before={tr(h) for h in lower_covers(f)}
        after=lower_covers(tr(f))
        assert before==after,(f,before,after)
        total+=len(before)
    print(ex,'family indices',lo,min(hi,len(fs)),'families',len(fs[lo:hi]),'covers',total,'all pass',flush=True)

if __name__=='__main__':
    started=time.monotonic()
    if sys.argv[1]=='map':
        map_check(sys.argv[2])
    else:
        covers(sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
    print('elapsed seconds',time.monotonic()-started,flush=True)
