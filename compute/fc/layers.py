import sys, functools
sys.argv=['x']
from verify7 import column_to
def parts(n, m=None, mn=1):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),mn-1,-1):
        for r in parts(n-p,p,mn): yield (p,)+r
@functools.lru_cache(None)
def col(w): return column_to(w)
def muN(nu,w):
    k=sum(w); x=tuple(sorted(list(nu)+[1]*(k-sum(nu)),reverse=True))
    return col(w).get(x,0)
for a in (2,3,4):
    for k in range(2*a+4, 2*a+11, 2):
        nu=(2,)*a
        tot={'L+':0,'L=':0,'L<':0}
        for s in range(2*a, k+1):
            for w in parts(s,mn=2):
                if len(w)>a+1 or w==(k,): continue
                v=muN(nu,w)
                if not v: continue
                key='L+' if len(w)==a+1 else ('L=' if len(w)==a else 'L<')
                tot[key]+=v
        c=muN(nu,(k,))
        print(a,k,"c",c,"-(sum)",-(tot['L+']+tot['L=']+tot['L<']),tot)
