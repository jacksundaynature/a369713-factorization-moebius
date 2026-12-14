from audit195 import *

def one(shape,u=None,v=None):
    start=time.monotonic(); P=Poset(shape)
    i=0 if u is None else P.idx[tuple(sorted(u))]
    j=P.n-1 if v is None else P.idx[tuple(sorted(v))]
    h=homology(P,P.up[i]&P.down[j]); assert h['euler']==P.mobius(i,j)
    out={'shape':shape,'elements':P.n,'u':P.p[i],'v':P.p[j],
         'interval_size':bin(P.up[i]&P.down[j]).count('1')+2,
         'dimension':len(P.p[i])-len(P.p[j])-2,'homology':h,
         'seconds':time.monotonic()-start,'rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    label=''.join(map(str,shape));(ROOT/('witness'+label+'.json')).write_text(json.dumps(out,indent=2))
    print(json.dumps(out),flush=True)

if __name__=='__main__':
    key=sys.argv[1]
    if key=='15':one((15,),[(x,) for x in (1,1,1,2,2,2,3,3)],[(7,),(8,)])
    elif key=='92':one((9,2),[(1,0),(2,0),(2,0),(3,0),(0,1),(1,1)],[(4,0),(2,1),(3,1)])
    else:one(tuple(map(int,key.split(','))))
