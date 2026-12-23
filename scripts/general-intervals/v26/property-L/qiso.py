"""Full test of Q(W,y)=(D,<=pack) -> [W,y] up to isomorphism (pairs of order isos commuting with the maps)."""
import sys,time
from collections import Counter,defaultdict
from ivl import P,isos,families,bracket,rankf
from pairs import T,realizations_by_y
class Deadline(Exception): pass
def packs(z,zp):
    """z packs into zp: members of z distributed over members of zp, sums contained"""
    caps=[Counter(g) for g in zp]
    zs=sorted(z,key=len,reverse=True)
    def rec(i):
        if i==len(zs): return True
        cg=Counter(zs[i]);seen=set()
        for j,c in enumerate(caps):
            key=(zp[j],tuple(sorted(c.items())))
            if key in seen: continue
            seen.add(key)
            if all(c[v]>=k for v,k in cg.items()):
                caps[j]=c-cg
                if rec(i+1): return True
                caps[j]=c
        return False
    return rec(0)
class Qd:
    def __init__(s,W,y,Rs=None):
        if Rs is None: Rs=realizations_by_y(T(W))[T(y)]
        s.p=P(W,y);s.D=sorted(families(Rs),key=lambda z:(rankf(z),z))
        s.q={z:bracket(s.p.W,z) for z in s.D};s.rk={z:rankf(z) for z in s.D}
        s.up={z:frozenset(u for u in s.D if s.rk[u]>s.rk[z] and packs(z,u)) for z in s.D}
        s.dn=defaultdict(set)
        for z in s.D:
            for u in s.up[z]: s.dn[u].add(z)
        s.fib=defaultdict(list)
        for z in s.D: s.fib[s.q[z]].append(z)
def qiso(A,B,cap=2000,deadline=None):
    """True/False, or None if the cap on interval isomorphisms or the deadline was hit"""
    if len(A.D)!=len(B.D): return False
    n=0
    for beta in isos(A.p,B.p):
        n+=1
        if n>cap: return None
        if any(len(A.fib[Z])!=len(B.fib[beta[Z]]) for Z in A.fib): continue
        al={};used=set()
        def rec(i):
            if deadline and time.time()>deadline: raise Deadline
            if i==len(A.D): return True
            z=A.D[i]
            for w in B.fib[beta[A.q[z]]]:
                if w in used or B.rk[w]!=A.rk[z]: continue
                if len(B.up[w])!=len(A.up[z]): continue
                # placed elements are of rank <= rank z; check down-relations
                ok=all((al[u] in B.dn[w])==(u in A.dn[z]) for u in al if A.rk[u]<A.rk[z])
                if not ok: continue
                al[z]=w;used.add(w)
                if rec(i+1): return True
                del al[z];used.discard(w)
            return False
        try:
            if rec(0): return True
        except Deadline: return None
    return False
if __name__=="__main__":
    A=Qd((1,1,3),(5,));B=Qd((1,1,1,2),(2,3));C=Qd((1,1,2),(4,))
    print(len(A.D),len(B.D),len(C.D),qiso(A,C),qiso(A,B))
