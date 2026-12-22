"""Independent universal packing-poset referee checks; no author code imported."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import time, json, signal, sys

def fam(gs): return tuple(sorted(tuple(sorted(g)) for g in gs))
def parse(s): return fam(s.split())
def rank(f): return sum(len(g)-1 for g in f)
def content(f): return tuple(sorted(c for g in f for c in g))
@lru_cache(None)
def lc(f):
    out=set()
    for i,g in enumerate(f):
        rest=f[:i]+f[i+1:]
        if len(g)==2: out.add(fam(rest)); continue
        for j in range(len(g)): out.add(fam(rest+(g[:j]+g[j+1:],)))
        for n in range(2,len(g)-1):
            for ix in combinations(range(len(g)),n):
                ix=set(ix); a=tuple(g[j] for j in range(len(g)) if j in ix); b=tuple(g[j] for j in range(len(g)) if j not in ix)
                out.add(fam(rest+(a,b)))
    return frozenset(out)
@lru_cache(None)
def ideal(f):
    out={f}
    for a in lc(f): out.update(ideal(a))
    return frozenset(out)
@lru_cache(None)
def successors(a, atoms):
    # Any rank >=2 image is an upper cover of a, and all its atoms
    # are already known. No new colour can occur above rank one.
    cols=sorted({c for at in atoms for c in at[0]})
    out=set()
    for at in atoms: out.add(fam(a+at))
    for i,g in enumerate(a):
        for c in cols: out.add(fam(a[:i]+a[i+1:]+(g+(c,),)))
        for j in range(i): out.add(fam(tuple(g0 for k,g0 in enumerate(a) if k not in (i,j))+(a[j]+g,)))
    return tuple(out)
def isos_fixed(src,tgt):
    # Enumerate ordinary ideal isomorphisms, including the top.
    ss=sorted(ideal(src),key=lambda f:(rank(f),f)); tt=ideal(tgt)
    by={}
    for t in tt: by.setdefault(rank(t),[]).append(t)
    mp={():()}; used={()}
    def rec(i):
        if i==len(ss): yield dict(mp); return
        s=ss[i]
        if s==(): yield from rec(i+1); return
        bd={mp[a] for a in lc(s)}
        for t in by.get(rank(s),[]):
            if t not in used and lc(t)==bd:
                mp[s]=t; used.add(t); yield from rec(i+1); used.remove(t); del mp[s]
    yield from rec(0)

class Search:
    def __init__(self,y,anchor,target,proper=False,require_simple=(),enumerate_all=False,limit=None):
        self.y=y; self.nodes=set(ideal(y)); self.nodes.discard(y) if proper else None
        self.anchor=anchor; self.target=target; self.req=set(require_simple)
        self.all=enumerate_all; self.limit=limit
        self.states=0; self.solutions=0; self.counterexample=None
        self.started=time.monotonic(); self.deadline=self.started+570
        self.covers={s:lc(s) for s in self.nodes}
    def run(self,callback=None):
        for mp in isos_fixed(self.anchor,self.target):
            if not set(mp)<=self.nodes: raise ValueError('anchor not in source')
            if any(s in mp and len(mp[s])!=1 for s in self.req): continue
            if self.dfs(mp,set(mp.values()),callback) and not self.all: break
        return {'states':self.states,'solutions':self.solutions,'seconds':round(time.monotonic()-self.started,3),'witness':self.counterexample}
    def dfs(self,mp,used,callback):
        self.states+=1
        if self.states%2048==0 and time.monotonic()>self.deadline: raise TimeoutError('570 second search limit')
        if len(mp)==len(self.nodes):
            self.solutions+=1
            if callback: callback(mp)
            if not self.all: self.counterexample={str(s):str(t) for s,t in mp.items()}; return True
            return self.limit is not None and self.solutions>=self.limit
        eligible=[s for s in self.nodes if s not in mp and self.covers[s]<=mp.keys()]
        hi=[s for s in eligible if rank(s)>1]
        if hi:
            best=None; opts=None
            for s in hi:
                bd=frozenset(mp[a] for a in self.covers[s])
                ats=tuple(sorted(t for t in used if rank(t)==1))
                cand=[t for t in successors(next(iter(bd)),ats) if t not in used and lc(t)==bd and (s not in self.req or len(t)==1)]
                if not cand: return False
                if opts is None or len(cand)<len(opts): best=s;opts=cand
            s=best
        else:
            # Choose the next atom to unlock as many low-rank constraints as possible.
            def score(a):
                return (-sum(1 for u in self.nodes if rank(u)==2 and a in self.covers[u] and len(self.covers[u]-mp.keys())==1),a)
            s=min(eligible,key=score)
            n=1+max((c for t in used for g in t for c in g),default=-1)
            opts=[]
            for a,b in combinations_with_replacement(range(n+2),2):
                if b==n+1 and a!=n: continue
                t=((a,b),)
                if t not in used: opts.append(t)
        for t in opts:
            mp[s]=t;used.add(t)
            stop=self.dfs(mp,used,callback)
            used.remove(t); del mp[s]
            if stop: return True
        return False

def check(label,y,x,proper=False,req=()):
    x=parse(x); target=((0,0,0),) if rank(x)==2 and len(lc(x))==1 else ((0,0,1),) if rank(x)==2 else ((0,0,0,0),)
    sr=Search(parse(y),x,target,proper,tuple(parse(a) for a in req))
    result=sr.run(); print(json.dumps({'label':label,'y':y,'x':x,**result}),flush=True); return result

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='c1':
        count=0
        for Q in ['aaaa','aaab','aabb','aabc','abcd']:
            for h in map(''.join,combinations_with_replacement('abcdef',2)):
                for g in sorted({''.join(x) for x in combinations(Q,2)}):
                    if g==h:continue
                    r=check('C1',Q+' '+h,g+' '+h)
                    assert r['solutions']==0
                count+=1
        print('C1 FAMILIES',count,flush=True)
    elif mode=='c2':
        jobs=[('aab aac','aa aa'),('aab aab','aa aa'),('aaa aab','aa aa'),('aa aabb','aa aa'),('aa aabc','aa aa'),('aa aaaa','aa aa')]
        for t1 in ['aab','abb','abc']:
            for t2 in ['aab','abb','abc']: jobs.append((t1+' '+t2,'ab ab'))
        # The two external colours need not coincide.
        jobs.append(('abc abd','ab ab'))
        for F in map(''.join,combinations_with_replacement('abcdef',2)): jobs.append(('ab abc '+F,'ab ab'))
        jobs.append(('ab aabb','ab ab'))
        for x in 'abcdef': jobs.append(('ab abc'+x,'ab ab'))
        jobs.extend([(y,'aaa aa') for y in ['aaa aaa','aaa aab','aaa aa aa']])
        for y,x in jobs:
            r=check('C2',y,x); assert r['solutions']==0
        print('C2 CASES',len(jobs),flush=True)
    elif mode=='c34':
        for y in ['aa ab aab','aa ab aaab']:
            for other in ['aa aa','aaa aa']:
                if parse(other) in ideal(parse(y)):
                    r=check('C3-joint',y,'ab ab',True,[other]); assert r['solutions']==0
        # The stronger parenthetical assertion for aaab.
        r=check('C3-strong','aa ab aaab','ab ab',True); assert r['solutions']==0
        for x in ['aaa aa','bbb bb']:
            r=check('C3','aa bb aaabbb',x,True); assert r['solutions']==0
        r=check('C3','ab aaaab','ab ab',True); assert r['solutions']==0
        for Q in ['aaaab','aaabb','aaabc']:
            r=check('C4','aa '+Q,'aaa aa'); assert r['solutions']==0
            # Needed when this rank-five family is the whole R.
            r=check('C4-proper','aa '+Q,'aaa aa',True); assert r['solutions']==0
        print('C3 C4 PASS',flush=True)
