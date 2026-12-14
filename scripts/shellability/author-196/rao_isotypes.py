"""Second exact RAO solver, memoized by upper-interval isomorphism type.

An isomorphism is an actual bijection preserving the entire order relation;
color refinement is only a filter, never accepted as an isomorphism proof.
The prefix set is transported along the bijection and remains part of the key.
"""
import json, sys, time, signal
from collections import Counter, defaultdict
from functools import lru_cache
from rao_search import build, dual_data, bits


def graph(vertices,up):
    k=len(vertices);ids={v:i for i,v in enumerate(vertices)}
    rows=[sum(1<<ids[w] for w in bits(up[v]) if w in ids) for v in vertices]
    def colors_of(signatures):
        values={s:i for i,s in enumerate(sorted(set(signatures)))}
        return [values[s] for s in signatures]
    colors=colors_of([(bin(m).count('1'),sum(bool(rows[j]&(1<<i)) for j in range(k)))
                     for i,m in enumerate(rows)])
    while True:
        sig=[(colors[i],tuple(sorted(colors[j] for j in bits(rows[i]))),
              tuple(sorted(colors[j] for j in range(k) if rows[j]&(1<<i)))) for i in range(k)]
        new=colors_of(sig)
        if len(set(new))==len(set(colors)):
            colors=new;break
        colors=new
    fingerprint=(k,tuple(sorted(Counter(sig).items())))
    return rows,colors,fingerprint


def iso(g,h):
    rows,col,fp=g;rr,cc,ff=h
    if fp!=ff:return None
    n=len(rows);classes=defaultdict(list)
    for j,c in enumerate(cc):classes[c].append(j)
    if Counter(col)!=Counter(cc):return None
    mapping={};used=set()
    def rec():
        if len(mapping)==n:return dict(mapping)
        best=None;choices=None
        for i in range(n):
            if i in mapping:continue
            possible=[j for j in classes[col[i]] if j not in used and all(
                bool(rows[i]&(1<<a))==bool(rr[j]&(1<<b)) and
                bool(rows[a]&(1<<i))==bool(rr[b]&(1<<j)) for a,b in mapping.items())]
            if not possible:return None
            if choices is None or len(possible)<len(choices):best=i;choices=possible
            if len(possible)==1:break
        for j in choices:
            mapping[best]=j;used.add(j)
            ans=rec()
            if ans is not None:return ans
            del mapping[best];used.remove(j)
        return None
    return rec()


def main():
    signal.alarm(300)
    shape=tuple(map(int,sys.argv[1].split(',')));dual='--dual' in sys.argv
    p,c,u=build(shape)
    if dual:p,c,u=dual_data(p,c,u)
    start=time.monotonic();groups=defaultdict(list);reps={};maps={};graphs={};vertices={}
    for x in reversed(range(len(p))):
        v=list(bits(u[x]));vertices[x]=v;g=graph(v,u)
        found=False
        for r in groups[g[2]]:
            m=iso(g,graphs[r])
            if m is not None:
                reps[x]=r;maps[x]={v[i]:vertices[r][j] for i,j in m.items()};found=True;break
        if not found:
            groups[g[2]].append(x);reps[x]=x;maps[x]={i:i for i in v};graphs[x]=g
        # Check the proposed bijection without relying on the isomorphism routine.
        mp=maps[x]
        assert len(set(mp.values()))==len(v) and set(mp.values())==set(bits(u[reps[x]]))
        assert all(bool(u[a]&(1<<b))==bool(u[mp[a]]&(1<<mp[b])) for a in v for b in v)
    attempts=0
    def solve(x,first):
        return canonical(reps[x],frozenset(maps[x][a] for a in first))
    @lru_cache(None)
    def canonical(x,first):
        nonlocal attempts
        atoms=frozenset(c[x])
        # Every upper child interval must admit an unconstrained RAO.
        if any(not solve(a,frozenset()) for a in atoms):return False
        @lru_cache(None)
        def prefix(s):
            nonlocal attempts
            if s==atoms:return True
            earlier_up=0
            for b in s:earlier_up|=u[b]
            choices=(first-s) or (atoms-s)
            for a in sorted(choices):
                attempts+=1
                old=frozenset(z for z in c[a] if earlier_up&(1<<z))
                witnessed=0
                for z in old:witnessed|=u[z]
                if u[a]&earlier_up&~witnessed:continue
                if solve(a,old) and prefix(s|{a}):return True
            return False
        return prefix(frozenset())
    result=solve(0,frozenset())
    out={'shape':shape,'dual':dual,'status':'yes' if result else 'no','elements':len(p),
         'upper_interval_types':len(graphs),'states':canonical.cache_info().currsize,
         'cache_hits':canonical.cache_info().hits,'attempts':attempts,'seconds':time.monotonic()-start,
         'isomorphisms':[{'x':x,'representative':reps[x],'map':maps[x]} for x in range(len(p))]}
    path='isotypes_'+'_'.join(map(str,shape))+('_dual' if dual else '')+'.json'
    json.dump(out,open(path,'w'))
    print(json.dumps({k:v for k,v in out.items() if k!='isomorphisms'},indent=2),flush=True)

if __name__=='__main__':main()
