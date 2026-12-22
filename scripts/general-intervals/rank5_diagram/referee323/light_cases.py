"""A five-second targeted check; no broad enumeration or heavy jobs."""
import runpy, signal, json
from collections import Counter
m=runpy.run_path('referee323.py'); globals().update({k:v for k,v in m.items() if not k.startswith('__')})
def stop(sig,frame): raise TimeoutError('five-second lightweight budget exhausted')
signal.signal(signal.SIGALRM,stop); signal.alarm(5)
specs=[]
def add(w,y,f): specs.append((tuple(sorted(w)),tuple(sorted(y)),fam(f)))
c=(3,3,3)
add([3]*9,[9,6,12],[c]*3)
add([3]*9+[5],[9,9,6,8],[c]*3)
add([3]*10,[9,9,6,6],[c]*3)
add([3]*9,[12,9,6],[(3,)*4]*2)
add([3]*7+[5]*3,[11,11,6,8],[(3,3,5)]*3)
add([3]*7,[9,12],[c]*2+[(3,3)])
add([3]*8,[9,15],[c]*3)
add([3]*8+[5],[9,9,11],[c]*3)
add([3]*8+[5]*2,[9,9,6,10],[c]*3)
add([5]*4+[3]*2+[7]*3,[8,12,12,15],[(3,5)]*2+[(5,7)]*3)
add([3]*6+[5]*3,[6,8,8,11],[(3,3)]*2+[(3,5)]*3)
add([3]*6+[5],[9,14],[c]*2+[(3,5)])
add([3]*6+[1,5],[9,9,6],[c]*2+[(1,3)])
add([3]*4+[5]*4+[7]*2,[8]*4+[14],[(3,5)]*5)
add([3]*10,[6]*3+[12],[(3,3)]*6)
add([3]*5+[5]*5+[7],[8]*4+[15],[(3,5)]*6)
out={'positive_N':[], 'failures':[], 'theorem2_by_rank':Counter(), 'cross_by_rank':Counter(), 'lemma_N_candidates':Counter(), 'rows':Counter()}
for w,y,f in specs:
    rs=[z for z in partitions(w) if sums(z)==y]
    a=Pair(w,y,rs)
    assert a.sf and rank(f)==a.r and len(f)>=2
    assert f not in a.d and covers(f)<=a.d
    row=nrow(f,w)
    out['positive_N'].append({'W':w,'y':y,'r':a.r,'row':row})
    if row is None: out['failures'].append({'case':'N','W':w,'y':y,'f':f})
    n,rr,bad,cc=almost(a); out['lemma_N_candidates'][a.r]+=n; out['rows'].update(rr)
    if bad: out['failures'].append({'case':'N-enumeration','W':w,'y':y,'f':bad})
for r in range(3,7):
    w=(3,)*(2*r); y=(6,)*r
    a=Pair(w,y,[z for z in partitions(w) if sums(z)==y])
    w=(3,)*r+(5,)*r; y=(8,)*r
    b=Pair(w,y,[z for z in partitions(w) if sums(z)==y])
    assert a.sf and b.sf and a.no_x and b.no_x
    for p,q in ((a,a),(b,b),(a,b)):
        count=0
        for be in iso_iter(p,q,100):
            count+=1; out['theorem2_by_rank'][r]+=1
            assert forced_gluing(p,q,be)
        assert count==1
        if p is not q: out['cross_by_rank'][r]+=count
out['rank6_marked_checks']=Counter()
w=(1,3,3,3,5)+(20,)*6; y=(6,9)+(40,)*3
p=Pair(w,y,[z for z in partitions(w) if sums(z)==y])
w=tuple(2*x for x in w); y=tuple(2*x for x in y)
q=Pair(w,y,[z for z in partitions(w) if sums(z)==y])
assert p.sf and q.sf and p.r==q.r==6
for a,b in ((p,p),(q,q),(p,q)):
    count=0
    for be in iso_iter(a,b,100):
        count+=1
        good=({be[v] for v in a.simple}==set(b.simple))
        marked=(len(a.marks)==len(b.marks) and all(be[v] in b.marks and be[m]==b.marks[be[v]] for v,m in a.marks.items()))
        actual=forced_gluing(a,b,be)
        assert actual==(good and marked)
        out['rank6_marked_checks']['good_marked' if good and marked else 'good_unmarked' if good else 'non_good']+=1
    assert count==6
out['complete']=True
print(json.dumps(out,indent=2,sort_keys=True))
