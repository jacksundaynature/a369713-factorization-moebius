import sys, functools, collections
K=int(sys.argv[1])
exec(open('gtab.py').read().split("for nu in [")[0].replace("K=int(sys.argv[1])","K=%d"%K))
cache={}
def GG(nu):
    if nu not in cache: cache[nu]=Grow(nu)
    return cache[nu]
ok=bad=0; ex=[]
for nu in Es:
    if len(nu)<2 or sum(nu)>K-4: continue
    g=GG(nu); nu2=nu[1:]
    g2=GG(nu2)
    for y,v in g.items():
        if len(y)<2 or y[0]<=y[1]+1: continue
        if y[0] < nu[0]+2: continue
        w=g2.get(y[1:],0)
        if abs(v)==abs(w): ok+=1
        else:
            bad+=1
            if len(ex)<6: ex.append((nu,y,v,w))
print(K,"peel ok",ok,"bad",bad,ex)
