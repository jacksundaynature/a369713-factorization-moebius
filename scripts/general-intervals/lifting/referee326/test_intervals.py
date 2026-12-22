"""Finite interval and proper-diagram checks from arithmetic definitions."""
from verify_u import *

def subgroups(W):
    cc=Counter(W); keys=sorted(cc)
    for ns in product(*(range(cc[a]+1) for a in keys)):
        g=tuple(a for a,n in zip(keys,ns) for _ in range(n))
        if len(g)>=2:yield g

def realizations(W,y):
    y=tuple(sorted(y)); out=set()
    def go(rem,targets,acc):
        if not targets:
            if not rem:out.add(fam(acc))
            return
        want=targets[0]
        for g in subgroups(rem):
            if sum(g)==want:
                d=Counter(rem);d.subtract(g)
                left=tuple(a for a,n in sorted(d.items()) for _ in range(n))
                go(left,targets[1:],acc+[g])
    go(tuple(sorted(W)),y,[])
    return out

def value(W,f):
    d=Counter(W);d.subtract(content(f))
    assert all(n>=0 for n in d.values())
    return tuple(sorted([a for a,n in d.items() for _ in range(n)]+[sum(g) for g in f]))

def diagram(W,y):
    R=realizations(W,y);D=set().union(*(ideal(f) for f in R)); q={f:value(W,f) for f in D}
    assert all(sum(g) not in W for f in D for g in f)
    return R,D,q

def fixed_isos(S,T):
    # Refine using rank and the labelled cover graph; then enumerate all bijections.
    S=set(S);T=set(T)
    ds={s:lc(s) for s in S};dt={t:lc(t) for t in T}
    us={s:set() for s in S};ut={t:set() for t in T}
    for s in S:
        for a in ds[s]:us[a].add(s)
    for t in T:
        for a in dt[t]:ut[a].add(t)
    cs={s:(rank(s),len(ds[s]),len(us[s])) for s in S};ct={t:(rank(t),len(dt[t]),len(ut[t])) for t in T}
    for _ in range(5):
        keys={('s',s):(cs[s],tuple(sorted(cs[a] for a in ds[s])),tuple(sorted(cs[a] for a in us[s]))) for s in S}
        keys.update({('t',t):(ct[t],tuple(sorted(ct[a] for a in dt[t])),tuple(sorted(ct[a] for a in ut[t]))) for t in T})
        ids={k:i for i,k in enumerate(sorted(set(keys.values())))}
        cs={s:ids[keys['s',s]] for s in S};ct={t:ids[keys['t',t]] for t in T}
    ss=sorted(S,key=lambda s:(rank(s),s)); by={}
    for t in T:by.setdefault((ct[t],lc(t)),[]).append(t)
    mp={};used=set()
    def go(i):
        if i==len(ss):yield dict(mp);return
        s=ss[i];bd=frozenset(mp[a] for a in ds[s])
        for t in by.get((cs[s],bd),[]):
            if t not in used:
                mp[s]=t;used.add(t);yield from go(i+1);used.remove(t);del mp[s]
    yield from go(0)

def run(label,W,y,Wp,yp):
    R,D,q=diagram(W,y);Rp,Dp,qp=diagram(Wp,yp)
    S=D-R;T=Dp-Rp
    counts=Counter()
    for mp in fixed_isos(S,T):
        counts['proper_diagram_isomorphisms']+=1
        beta={};inv={};ok=True
        for s,t in mp.items():
            if (q[s] in beta and beta[q[s]]!=qp[t]) or (qp[t] in inv and inv[qp[t]]!=q[s]):ok=False;break
            beta[q[s]]=qp[t];inv[qp[t]]=q[s]
        if not ok:continue
        counts['fibre_preserving']+=1
        changes=any((len(s)==1)!=(len(t)==1) for s,t in mp.items())
        counts['changes_simplicity']+=int(changes)
        target_bd={lc(f):f for f in Rp}
        topmap={}
        for f in R:
            bd=frozenset(mp[a] for a in lc(f))
            assert bd in target_bd,(label,'failed top extension',f,bd)
            topmap[f]=target_bd[bd]
        assert set(topmap.values())==Rp
        full=mp|topmap
        # Exact image of every cover; exact fibres including the top.
        assert all(frozenset(full[a] for a in lc(f))==lc(full[f]) for f in D)
        beta[tuple(sorted(y))]=tuple(sorted(yp))
        assert all(beta[q[f]]==qp[full[f]] for f in D)
        assert len(set(full.values()))==len(Dp)
        counts['extends']+=1
    print(json.dumps({'case':label,'W':W,'y':y,'Wp':Wp,'yp':yp,'realizations':[len(R),len(Rp)],'diagram_sizes':[len(D),len(Dp)],'interval_sizes':[len(set(q.values())),len(set(qp.values()))],'counts':dict(counts)}),flush=True)

if __name__=='__main__':
    signal.alarm(580)
    run('rank5-rule-R2',[1]*5+[100]*3,[2,102,201],[1]*4+[100]*3,[103,201])
    run('rank6-rule-R2',[1]*5+[100]*3+[10000]*2,[2,102,201,20000],[1]*4+[100]*3+[10000]*2,[103,201,20000])
    run('rank5-small-component',[1]*6+[100,10000],[3,3,10100],[1]*6+[100,10000],[3,3,10100])
    run('rank6-small-component',[1]*6+[100,100]*1+[10000,10000],[3,3,10100,10100],[1]*6+[100,100]+[10000,10000],[3,3,10100,10100])
    small=[1,3,3,3,5]
    run('rank5-Delta-times-B2',small+[100,100,10000],[6,9,10200],small+[100,100,100,10000],[6,9,200,10100])
