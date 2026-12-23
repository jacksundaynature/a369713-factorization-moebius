"""Independent check of examples in ANS-339 4.8 and of the reduction of the singleton-arm proof (review337_339.md)."""
import sys,itertools
from collections import Counter
def realiz(W,y):
    out=set();W=tuple(sorted(W))
    def rec(cnt,ys,acc):
        if not ys:
            if not sum(cnt.values()): out.add(tuple(sorted(acc)))
            return
        t=ys[0];vals=sorted(v for v in cnt if cnt[v])
        def sub(i,s,cur):
            if s==0:
                if len(cur)>1:
                    c2=cnt.copy();c2.subtract(cur);rec(c2,ys[1:],acc+[tuple(cur)])
                return
            if i==len(vals) or s<0: return
            v=vals[i]
            for k in range(cnt[v]+1):
                if k*v>s: break
                sub(i+1,s-k*v,cur+[v]*k)
        sub(0,t,[])
    rec(Counter(W),sorted(y,reverse=True),[]);return sorted(out)
def subs(g):
    c=sorted(Counter(g).items())
    for ks in itertools.product(*[range(n+1) for v,n in c]):
        s=tuple(v for (v,n),k in zip(c,ks) for _ in range(k))
        if len(s)>1: yield s
def check(W,y,c):
    R=realiz(W,y);M={s for r in R for g in r for s in subs(g)}
    sf=not any(sum(s) in set(W) for s in M)
    print('W',W,'y',y,'sumfree',sf,'#real',len(R),'|M|',len(M),'c^2xe in M',any(Counter(s)[c]>=2 and len(s)==4 and sum(s)==4*c and len(set(s))==3 for s in M))
    for r in R: print('   ',r)
    return R
check((7,13,24,29,83,90,90,100,100,100,110,110),(173,183,200,300),100)
check((17,23,29,36,90,90,95,95,100,100,100,110),(190,195,200,300),100)
check((17,23,33,39,44,90,90,100,100,100,110,110),(173,183,200,300),100)
# reduction used in the shortened argument: symbolic check over all content matchings by linear algebra (generic values of C,X,p,q,v)
import fractions
from itertools import permutations
from sympy import symbols,linsolve,Eq,simplify,Matrix
C,X,P,Q,T,v=symbols('C X P Q T v');E=2*C-X
def core(a,b,sol):
    f=lambda z:simplify(z.subs(sol))
    a,b=f(a),f(b)
    return any((simplify(a-f(s))==0 and simplify(b-f(t))==0) or (simplify(b-f(s))==0 and simplify(a-f(t))==0) for s,t in((C,C),(C,X),(C,E),(X,E)))
from sympy import solve
seen=set()
for perm in permutations([X,None,None,None]): pass
L=[C,P,Q,T]
for i in (1,2,3):            # which of P,Q,T equals X
    rest=[L[j] for j in range(4) if j!=i]
    for d in range(3):       # D
        D=rest[d];R,S=[rest[j] for j in range(3) if j!=d]
        for pm in permutations([C+X,R+S,D+v]):
            eqs=[L[i]-X]+[a-b for a,b in zip([2*C,P+Q,T+v],pm)]
            sol=solve(eqs,[P,Q,T,v],dict=True)
            for s in sol:
                g=lambda z:simplify(z.subs(s).subs(s))
                if any(simplify(z)==0 for z in(g(v)-C,g(v)-X,g(v)-E)): continue
                if core(P,Q,s) or core(R,S,s): continue
                if simplify(C-X)==0: continue
                key=(str(L[i]),str(D),str({k:str(z) for k,z in s.items()}))
                print('survives: X=',L[i],' D=',D,' RS=',R,S,' ',s,' sum PQ=C+X:',g(P+Q-C-X)==0,' sum TV=C+X:',g(T+v-C-X)==0)
