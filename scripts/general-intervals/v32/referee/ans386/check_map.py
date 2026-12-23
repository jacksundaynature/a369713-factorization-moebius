"""Check the displayed map by exact families and lower-cover sets."""
from independent import ROOT, canon, partitions, load
from itertools import product
import json
import pickle
import sys
import time

def lower(f, d):
    out=set()
    for j,g in enumerate(f):
        if j and f[j-1]==g:
            continue
        rest=f[:j]+f[j+1:]
        out.update(canon(rest+s) for s in d['splits'][g])
    return out

def build():
    a,b=load('A'),load('B')
    def ids(f,d):
        return canon(d['gi'][canon(g)] for g in f)
    def states(classes,d):
        out={()}
        for c in classes:
            fs={ids([g for g in p if len(g)>=2],d) for p in partitions(canon(c))}
            out={canon(f+h) for f in out for h in fs}
        return out
    x,y,z,t=96,48,198,324
    xx,xy,xxx,xxy,xxxx,xxxy,G=(x,x),(x,y),(x,x,x),(x,x,y),(x,x,x,x),(x,x,x,y),(x,x,x,x,y)
    zz,zt,zzz,zzt,zzzt=(z,z),(z,t),(z,z,z),(z,z,t),(z,z,z,t)
    rows=[((),()),((xx,),(zz,)),((xy,),(zt,)),((xxx,),(zz,zz)),((xxy,),(zzt,)),
          ((xx,xx),(zzz,)),((xx,xy),(zz,zt)),((xxx,xy),(zz,zz,zt)),
          ((xx,xxy),(zzzt,)),((xxxy,),(zz,zzt)),((xxxx,),(zz,zzz)),((G,),(zz,zzzt))]
    special1={ids(s,a):ids(v,b) for s,v in rows}
    assert set(special1)==states([G],a)
    assert set(special1.values())==states([zz,zzzt],b)

    u,v,p,q=69,225,192,12
    replacement={canon((u,u)):[(p,p)],canon((u,v)):[(p,q)],canon((u,u,v)):[(p,p,q)],
                 canon((u,u,u)):[(p,p),(p,p)],canon((u,u,u,v)):[(p,p),(p,p,q)]}
    special0={f:ids([h for i in f for h in replacement[a['groups'][i]]],b)
              for f in states([(u,u,u,v)],a)}
    assert set(special0.values())==states([(p,p),(p,p,q)],b)
    def rename(src,tgt):
        rho=dict(zip(src,tgt))
        return {f:ids([canon(rho[w] for w in a['groups'][i]) for i in f],b)
                for f in states([src],a)}
    ren1=[((69,66,102),(192,68,206)),((69,184,257),(192,5,250)),
          ((69,95,182),(192,85,292)),((225,301,88),(192,97,170)),
          ((221,5,403),(12,47,212)),((136,113,116),(56,152,176))]
    ren0=[((96,48,221),(198,324,47)),((96,66,184),(198,68,5)),
          ((96,5,136),(198,212,56)),((96,113,301),(198,152,97)),
          ((95,403,116),(198,85,176)),((102,257,182,88),(206,250,292,170))]
    factors1=[special1]+[rename(s,t) for s,t in ren1]
    factors0=[special0]+[rename(s,t) for s,t in ren0]
    local_edges=0
    for factor in factors1+factors0:
        assert len(set(factor.values()))==len(factor)
        for f,h in factor.items():
            lc=lower(f,a)
            assert {factor[g] for g in lc}==lower(h,b)
            local_edges+=len(lc)
    alpha={}
    for k,factors in enumerate((factors1,factors0)):
        fs={():()}
        for factor in factors:
            new={}
            for f,h in fs.items():
                for g,l in factor.items():
                    key=canon(f+g)
                    val=canon(h+l)
                    assert key not in new or new[key]==val
                    new[key]=val
            fs=new
        assert set(fs)==a['branches'][k]
        assert set(fs.values())==b['branches'][k]
        for f,h in fs.items():
            assert f not in alpha or alpha[f]==h
            alpha[f]=h
    assert len(alpha)==len(a['families'])==len(set(alpha.values()))
    assert set(alpha.values())==set(b['families'])
    for R in ('R1','R0'):
        assert alpha[ids(a[R],a)]==ids(b[R],b)
    with (ROOT/'alpha.pkl').open('wb') as out:
        pickle.dump(alpha,out,pickle.HIGHEST_PROTOCOL)
    print(json.dumps(dict(map_size=len(alpha),local_factors=14,local_covers_checked=local_edges,
                         branch_maps_bijective=True,overlap_maps_agree=True,
                         equivalence_preserved=True)),flush=True)

def check(start,stop):
    a,b=load('A'),load('B')
    with (ROOT/'alpha.pkl').open('rb') as f:
        alpha=pickle.load(f)
    stop=min(stop,len(a['families']))
    edges=0
    for f in a['families'][start:stop]:
        lc=lower(f,a)
        assert {alpha[g] for g in lc}==lower(alpha[f],b),f
        edges+=len(lc)
    print(json.dumps(dict(start=start,stop=stop,families=stop-start,
                         cover_incidences=edges,all_lower_cover_sets_match=True)),flush=True)

if __name__=='__main__':
    tick=time.monotonic()
    if sys.argv[1]=='build':
        build()
    else:
        check(int(sys.argv[1]),int(sys.argv[2]))
    print('elapsed_seconds',round(time.monotonic()-tick,3),flush=True)
