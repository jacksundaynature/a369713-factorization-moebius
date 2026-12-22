"""Test whether distinct marked elements have independent marginal orbits."""
from audit import *
import math

def main():
    hist=Counter();coupled=[];multi=[]
    classes=pickle.load(open('out/marked_classes.pkl','rb'))
    for p in classes:
        hist[len(p['marks'])]+=1
        if len(p['marks'])<2:continue
        tops=sorted(p['marks']);ms=[p['marks'][v] for v in tops]
        autos=[f for f in maps(p,p) if all(f[v]==v for v in tops)]
        orb={tuple(f[a] for a in ms) for f in autos}
        marg=[{f[a] for f in autos} for a in ms]
        row={'elements':len(p['lo']),'marks':len(tops),'orbit':len(orb),'marginals':[len(s) for s in marg]}
        multi.append(row)
        if len(orb)!=math.prod(map(len,marg)):coupled.append((row,p['t']))
    out={'class_mark_count_distribution':dict(hist),'multiple_mark_classes':multi,'coupled':coupled}
    with open('out/interactions.json','w') as f:json.dump(out,f,indent=2)
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
