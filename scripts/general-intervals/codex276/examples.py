"""Independent realization tests for simultaneous replacements."""
from attack import *

def replace_many(w,y,gs,mask):
    w=list(w); y=list(y)
    for i,(u,k,v) in enumerate(gs):
        if mask>>i&1:
            b=k*u+(v or 0); w.append(u); y.remove(b); y.extend((2*u,b-u))
    return tuple(sorted(w)),tuple(sorted(y))

def expected(rs,gs,mask):
    out=set()
    for r in rs:
        r=list(r)
        for i,(u,k,v) in enumerate(gs):
            if mask>>i&1:
                r.remove(tuple(sorted((u,)*k+((v,) if v else ()))))
                r.extend(((u,u),tuple(sorted((u,)*(k-1)+((v,) if v else ())))))
        out.add(tuple(sorted(r)))
    return out

def c12(rs,ms,g):
    u,k,v=g; G=tuple(sorted((u,)*k+((v,) if v else ())))
    def one(r):
        r=list(r)
        if G not in r:return False
        r.remove(G)
        return all(c.count(u)<=1 for c in r)
    tg={h for h in subbags(G,2) if h.count(u)>=2}
    ss={sum(h) for h in tg}
    return all(one(r) for r in rs),all(sum(h) not in ss for h in ms-tg)

def low_ranks(w,rs,rmax=3):
    wc=Counter(w); sets=[set() for _ in range(rmax+1)]; rawsets=[set() for _ in range(rmax+1)]
    for r in rs:
        local=[]
        for g in r:
            by=defaultdict(set)
            for p in partitions(g):
                f=raw(p); rk=sum(len(a)-1 for a in f)
                if rk<=rmax:by[rk].add(f)
            local.append(by)
        cur={0:{()}}
        for by in local:
            nxt=defaultdict(set)
            for a,fa in cur.items():
                for b,fb in by.items():
                    if a+b<=rmax:
                        for x in fa:
                            for yy in fb:nxt[a+b].add(tuple(sorted(x+yy)))
            cur=nxt
        for rk,fs in cur.items():rawsets[rk].update(fs)
    for rk,fs in enumerate(rawsets):
        for f in fs:
            rem=wc-Counter(x for g in f for x in g)
            sets[rk].add(tuple(sorted(tuple(rem.elements())+tuple(map(sum,f)))))
    return list(map(len,sets)),list(map(len,rawsets))

cases={
'9.8':([38,38,40,43,70,76,77,114,116,116,116,118,119,155],[154,194,234,306,348],[(116,3,None)]),
'9.16':([10,11,40,40,40,42]+[119]*4+[160,160,198]+[317]*3+[504,505],[476,518,596,596,951],[(317,3,None),(119,4,None)]),
'9.20':([376]*3+[636]*2+[1678]*2+[2127,2520]+[3344]*2+[3346]+[3551]*2+[5028,5034,7572]+[8166]*4+[9230]*3+[9432]*4+[12546,17562],[17598,24288,28049,28672,31026,43730],[(8166,3,3551),(9432,3,376)]),
'26':([56]*2+[59,116]+[166]*3+[236]*2+[285,287]+[462]*2+[802]*4+[908]*2+[1026]*4+[1477,1714,1826],[1828,2405,2572,2743,3364,3986],[(1026,3,908),(802,3,166)])}

def run(name):
    w,y,gs=cases[name];w=tuple(sorted(w));y=tuple(sorted(y));rs=realize(w,y);ms=group_set(rs)
    print('CASE',name,'blocks',len(w),'C1_C2',[c12(rs,ms,g) for g in gs],flush=True)
    data={}
    for mask in range(1<<len(gs)):
        ww,yy=replace_many(w,y,gs,mask);rr=realize(ww,yy);mm=group_set(rr);std=expected(rs,gs,mask)
        extra=set(rr)-std
        out={'blocks':len(ww),'realizations':len(rr),'standard':len(std),'extra':len(extra),'groups':len(mm),'sumfree':not any(sum(g) in ww for g in mm),'reduced':not(set(ww)&set(yy))}
        if name in ('9.8','9.16'):
            p=interval(ww,yy,rr)
            out.update(elements=len(p['zs']),raw_families=len(p['fams']))
        else:
            ranks,rawr=low_ranks(ww,rr,3);out.update(ranks=ranks,raw_ranks=rawr)
        print('mask',mask,json.dumps(out),flush=True)
        data[mask]=out
        if extra:
            ex=sorted(extra)[0]
            print('extra_realization',ex,flush=True)
            special={s for i,(u,k,v) in enumerate(gs) if mask>>i&1 for s in (2*u,(k-1)*u+(v or 0))}
            witnesses=[a for a in ex if sum(a) in special and a not in ms]
            print('new_special_groups',witnesses,flush=True)
    with open('examples_'+name+'.json','w') as f:json.dump(data,f,indent=2)

if __name__=='__main__':run(sys.argv[1])
