"""Audit saved census arithmetic and independently test a bounded sample."""
from refcheck import *
from verify_moves import check_N,check_B
from pathlib import Path
p=Path('../census')
s=pickle.load(open(p/'stage2.pkl','rb'))
raw=Counter();rawgroups=[]
for path in sorted(p.glob('c_*.out')):
    for line in path.read_text().splitlines():
        raw[line.split()[0] if line.split() else 'blank']+=1
        if line.startswith('SPLIT'):
            rawgroups.append(tuple(int(t.split(':')[1]) for t in line.split()[1:]))
print('raw records',dict(raw),'split unique',len(set(rawgroups)),'saved match',set(rawgroups)=={z[0] for z in s},flush=True)
labels=Counter();rows=[];notcomplete=Counter()
for g,ps,rr in s:
    assert set(g)==set(ps)
    assert len(rr)==len(g)*(len(g)-1)//2
    for pair,v in rr.items():
        if v==('gluing',):lab='gluing'
        else:
            n,full,dd=v
            if not n:lab='noniso'
            else:
                ns=any(k.startswith('N*') for k in dd);bp=any("B'" in k for k in dd)
                lab='both' if ns and bp else 'N only' if ns else 'B only' if bp else 'neither'
            if not full:notcomplete[lab]+=1
        labels[lab]+=1;rows.append((pair,ps,v,lab))
print('labels',dict(labels),'incomplete iso searches',dict(notcomplete),flush=True)
# Pick fixed samples, including every edge of the four-vertex set.
chosen=[]
for lab,count in [('both',6),('N only',13),('B only',1),('neither',1),('noniso',11)]:
    eligible=[r for r in rows if r[3]==lab and r[2][1]]
    chosen.extend(sorted(eligible,key=lambda r:(r[2][0],r[0]))[:count])
quad=next(g for g,_,_ in s if len(g)==4)
chosen.extend(r for r in rows if set(r[0])<=set(quad) and r not in chosen)
for pair,ps,old,lab in chosen:
    a,b=(Diagram(*ps[i]) for i in pair);maps=isomorphisms(a,b)
    ncert=[];bcert=[]
    # Every isomorphism is enumerated; stop certificate search once each desired positive exists.
    for m in maps:
        if not ncert:
            good,cert=check_N(a,b,m)
            if good:ncert.append(cert)
        if not bcert:
            cert=check_B(a,b,m)
            if cert is not None:bcert.append(cert)
        if ncert and bcert:break
    got='noniso' if not maps else 'both' if ncert and bcert else 'N only' if ncert else 'B only' if bcert else 'neither'
    print('sample',pair,lab,'got',got,'D',len(a.d),len(b.d),'I',len(a.fib),len(b.fib),'isos',len(maps),flush=True)
    assert lab==got
print('sample done',len(chosen),flush=True)
