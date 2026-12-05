import sys, collections
exec(open('hchain.py').read().split("maxH=0; bad=0")[0])
worst=0
stats=collections.Counter()
for nu in E:
    if term(nu) or nu==top or len(nu)<2: continue
    H=collections.defaultdict(int); H[nu]=1
    for y in order:
        if H[y]==0 or term(y): continue
        for z in surv(y): H[z]-=H[y]
    drops=[len(nu)-len(z) for z in H if term(z) and H[z]]
    if drops:
        stats[max(drops)]+=1
print(K,"distribution of max merges (len(nu)-len(z)) with H!=0:",dict(sorted(stats.items())))
