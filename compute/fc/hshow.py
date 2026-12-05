import sys, collections
exec(open('hchain.py').read().split("maxH=0; bad=0")[0])
for s in sys.argv[2:]:
    nu=tuple(int(c) for c in s)
    H=collections.defaultdict(int); H[nu]=1
    for y in order:
        if H[y]==0 or term(y): continue
        for z in surv(y): H[z]-=H[y]
    print(s, {''.join(map(str,z)) if z else '()':v for z,v in sorted(H.items(),key=lambda t:(len(t[0]),t[0])) if term(z) and v})
