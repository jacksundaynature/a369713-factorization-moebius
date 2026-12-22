from verify_u import *
import sys

def test(s):
    R=parse(s); nodes=ideal(R)-{R}; bd=lc(R)
    partitions=[]
    for mask in range(1,1<<(len(R)-1)):
        A=fam(g for i,g in enumerate(R) if mask>>i&1)
        B=fam(g for i,g in enumerate(R) if not(mask>>i&1))
        cross=set()
        for a in ideal(A)-{()}:
            for b in ideal(B)-{()}:
                x=fam(a+b)
                if x!=R and rank(x) in (2,3):cross.add(x)
        partitions.append((A,B,cross))
    counts=Counter()
    def verify(mp):
        counts['all']+=1
        if any((len(x)==1)!=(len(mp[x])==1) for x in nodes): counts['changes_simplicity']+=1
        good=[(A,B) for A,B,cross in partitions if all(len(mp[x])!=1 for x in cross)]
        if not good: raise AssertionError(('NO PARTITION',s,mp))
        A,B=good[0]; z=fam(mp[A]+mp[B])
        assert lc(z)==frozenset(mp[a] for a in bd)
        assert ideal(z)==frozenset(mp.values())|{z}
        if len(z)==1: raise AssertionError('simple top')
    search=Search(R,(),(),proper=True,enumerate_all=True)
    result=search.run(verify)
    print(json.dumps({'R':s,'rank':rank(R),'ideal_size':len(ideal(R)),'counts':dict(counts),**result}),flush=True)

if __name__=='__main__':
    signal.alarm(580)
    for s in sys.argv[1:]:test(s)
