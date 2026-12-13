"""Exact coatom-deletion experiments for obstruction propagation."""
import json,time
import signal
from homology185 import *


def deletion(shape,i):
    E,L,U=make_poset(shape)
    mu=list(shape)
    mu[i]-=1
    unit=tuple(int(i==j) for j in range(len(shape)))
    t=E.index(tuple(sorted([tuple(mu),unit])))
    P=[x for x in range(1,len(E)-1) if x!=t]
    C,_=filtered_complex(E,L,P)
    hom,_=C.homology()
    return dict(shape=shape,removed_coordinate=i,mu=mu,coatom=t,homology=hom)


def new_colour(mu):
    shape=tuple(mu)+(2,)
    E,L,U=make_poset(shape)
    t=E.index(tuple(sorted([tuple(mu)+(0,),(0,)*len(mu)+(2,)])))
    P=[x for x in range(1,len(E)-1) if x!=t]
    C,_=filtered_complex(E,L,P)
    hom,_=C.homology()
    return dict(shape=shape,mu=mu,new_colour=2,coatom=t,homology=hom)


if __name__=='__main__':
    import sys
    if '--new-colour' in sys.argv:
        out=[]
        for mu in [(4,4),(4,2,2),(2,2,2,2)]:
            signal.alarm(840)
            started=time.monotonic()
            r=new_colour(mu)
            r['seconds']=time.monotonic()-started
            signal.alarm(0)
            out.append(r)
            print(json.dumps(r),flush=True)
            with open('new_colour_deletions185.json','w') as f:
                json.dump(out,f,indent=2)
        sys.exit(0)
    out=[]
    for shape,i in [((5,4),0),((6,4),0),((5,5),1),((5,2,2),0),((4,3,2),1),((3,2,2,2),0),((4,2,2,2),0),((3,3,2,2),1),((7,4),0),((8,4),0),((9,4),0),((10,4),0)]:
        signal.alarm(840)
        started=time.monotonic()
        r=deletion(shape,i)
        signal.alarm(0)
        r['seconds']=time.monotonic()-started
        print(json.dumps(r),flush=True)
        out.append(r)
        with open('deletion185.json','w') as f:
            json.dump(out,f,indent=2)
