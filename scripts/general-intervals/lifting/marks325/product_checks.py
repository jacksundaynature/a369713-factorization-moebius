"""All rank-five products occurring in the stated infinite product class."""
from examples import *

specs=[
    ((1,3,3,3,5)+(100,100,100),(6,9,300),33),
    ((1,3,3,3,5)+(100,100,1000,1000),(6,9,200,2000),44),
    ((1,3,3,3,5)+(100,1000,10000),(6,9,11100),55),
    ((1,3,3,3,3,3,5)+(100,100),(6,6,9,200),34),
    ((1,3,3,3,3,3,3,3,5),(6,6,6,9),23),
]
classes=pickle.load(open('out/marked_classes.pkl','rb'))
out=[]
for w,y,n in specs:
    p=numeric(w,y); assert len(p['lo'])==n
    assert len(p['marks'])==1
    rep=next(q for q in classes if next(maps(p,q),None) is not None)
    assert next(maps(p,rep,True),None) is not None
    mark=next(iter(p['marks'].values()));aa=list(maps(p,p))
    assert len({f[mark] for f in aa})==3
    out.append({'elements':n,'automorphisms':len(aa),'mark_orbit_size':3})
with open('out/product_checks.json','w') as f:json.dump(out,f,indent=2)
print(json.dumps(out,indent=2))
