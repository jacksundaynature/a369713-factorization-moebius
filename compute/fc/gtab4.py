import sys, functools, collections
K=int(sys.argv[1])
exec(open('gtab.py').read().split("for nu in [")[0].replace("K=int(sys.argv[1])","K=%d"%K))
for nu in [(3,2,2),(2,2,2),(3,3,2)]:
    g=Grow(nu)
    grp=collections.defaultdict(set)
    for y,v in g.items():
        if len(y)==4 and v: grp[y[1:]].add((y[0],v))
    out={}
    for key in sorted(grp):
        vals=sorted(grp[key])
        mags=sorted(set(abs(v) for a,v in vals if a>key[0]))
        out[key]=(mags, [v for a,v in vals if a==key[0]])
    print(nu, out)
