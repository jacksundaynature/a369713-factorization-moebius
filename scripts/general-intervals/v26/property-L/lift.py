"""Minimal lift. V = Q-span of c(g_i)-c(h_i) over all z~z' in D (matched so that sigma(g_i)=sigma(h_i); all matchings).
For a pair with property L the values in Q^d/V give the same realizations, D and ~ ; the lift is sum-free iff no c(g)-e_w lies in V."""
import sys,pickle,glob
from fractions import Fraction
from collections import defaultdict,Counter
from ivl import families,bracket
from pairs import T,groups
class Span:
    def __init__(s): s.b={}          # pivot -> row (pivot entry 1)
    def red(s,v):
        v=[Fraction(x) for x in v]
        for i in range(len(v)):
            if v[i] and i in s.b:
                c=v[i];v=[a-c*b for a,b in zip(v,s.b[i])]
        return v
    def add(s,v):
        v=s.red(v)
        for i,x in enumerate(v):
            if x: s.b[i]=[a/x for a in v];return True
        return False
    def has(s,v): return not any(s.red(v))
def analyse(W,Rs):
    """returns (L holds?, dim V, violations [(g,w)], bad [(g,w) with c(g)-e_w in V])"""
    let=sorted(set(W));ix={v:i for i,v in enumerate(let)}
    def c(g):
        r=[0]*len(let)
        for v in g: r[ix[v]]+=1
        return r
    fib=defaultdict(list)
    for z in families(Rs): fib[bracket(W,z)].append(z)
    S=Span();L=True
    for zs in fib.values():
        if len(zs)<2: continue
        cont={T(v for g in z for v in g) for z in zs}
        if len(cont)>1: return False,None,None,None
        by={}
        for z in zs:
            for g in z:
                s=sum(g)
                if s in by:
                    if by[s]!=g: S.add([a-b for a,b in zip(c(by[s]),c(g))])
                else: by[s]=g
    viol=[(g,sum(g)) for g in groups(Rs) if sum(g) in ix]
    bad=[(g,w) for g,w in viol if S.has([a-b for a,b in zip(c(g),c((w,)))])]
    return L,len(S.b),viol,bad
if __name__=="__main__":
    recs,cls=pickle.load(open('out/classes.pkl','rb'))
    lf={};[lf.update(pickle.load(open(f,'rb'))) for f in glob.glob('out/lf_*_3.pkl')]
    st=Counter();shape=Counter()
    for i,r in enumerate(recs):
        if r['sf'] or not lf[i][0]: continue
        L,d,viol,bad=analyse(r['W'],r['Rs']);assert L and viol
        st[('dimV',d,'liftable',not bad)]+=1
        if bad: print("BAD",r['W'],r['y'],r['Rs'],bad)
        for g,w in viol:
            for R in r['Rs']:
                for t in R:
                    if not Counter(g)-Counter(t): shape[(T(g+(w,))==t, r['W'].count(w))]+=1
    print(st);print("class containing g equals g+{w}? , multiplicity of w:",shape)
