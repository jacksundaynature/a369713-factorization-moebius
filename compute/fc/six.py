import sys, itertools
sys.setrecursionlimit(100000)
exec(open('red.py').read().split("bad=cnt=0")[0])
for a in (1,2,3,4):
    w=(6,)*a
    res={}
    for nu in itertools.combinations_with_replacement([6,5,4,3,2],a):
        res[nu]=muN(P(*nu),w)
    print(a, {"".join(map(str,k)):v for k,v in res.items()})
