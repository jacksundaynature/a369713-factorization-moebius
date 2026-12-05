import sys,collections
for fn in sys.argv[1:]:
    D=collections.defaultdict(lambda:[0,0,0,0.0])
    for l in open(fn):
        if not l.startswith('x '): continue
        f=l.split(); x=list(map(int,f[1].split(','))); crit=int(f[3]); mu=abs(int(f[5])); mm=int(f[7]); inv=float(f[13])
        t=x.count(2); d=D[t]; d[0]+=crit; d[1]+=mu; d[2]=max(d[2],mm); d[3]=max(d[3],inv)
    print(fn, ' | '.join(f"2s={t}: crit {d[0]} |mu| {d[1]} ratio {d[0]/max(d[1],1):.2f} maxm {d[2]} inv/r {d[3]:.2f}" for t,d in sorted(D.items())))
