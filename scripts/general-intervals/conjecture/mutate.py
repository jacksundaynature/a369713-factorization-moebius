# Attach template pieces (Thm 4.1 partners, R2, product rule, R3/I3 colour swaps) to coincidence parts,
# with the piece's symbols p,q taken from {u, v, values of the coincidence part, fresh colours}.
# Checks S' (R2 rewriting + separation + P1,P2,P3') against isomorphism in both directions.
import itertools, sys, time
from sconj3 import *
from sconj2 import conj_equiv
NEXT = int(sys.argv[1]) if len(sys.argv) > 1 else 3
def e(i): return tuple(1 if j==i else 0 for j in range(4))
u,v,fa,fb=e(0),e(1),e(2),e(3)
def emb(t): return (t[0],t[1],0,0)
lib=[]
pool=[(x,c) for x in range(2) for c in range(5) if (x,c)!=(0,0)]
seen=set()
for n in range(2,NEXT+1):
  for ext in itertools.combinations_with_replacement(pool,n):
    WR=[(1,0),(0,1)]+list(ext)
    for P in mset_partitions(tuple(sorted(WR))):
      yR=tuple(sorted(vsum(g,2) for g in P))
      if (tuple(sorted(WR)),yR) in seen: continue
      seen.add((tuple(sorted(WR)),yR))
      I=Interval(WR,list(yR))
      if I.coincidence_free or not hyp_weak(I) or len(I.Z)>60: continue
      lib.append(([emb(t) for t in WR],[emb(t) for t in yR]))
print("library",len(lib),flush=True)
T = {  # name: (A groups, B groups) over symbols 'p','q','a','b'
 'R2':    ([['p','p','p','q']], [['p','p'],['p','p','q']]),
 'R2k4':  ([['p','p','p','p','q']], [['p','p'],['p','p','p','q']]),
 'R2e0':  ([['p','p','p']], [['p','p'],['p','p']]),
 'u3ab':  ([['p','p','p']], [['a','b'],['a','b']]),
 'u4':    ([['p','p','p','p']], [['p','p'],['p','p','p']]),
 '31b':   ([['p','p','p','q']], [['p','q'],['p','p','q']]),
 'prod':  ([['p','p','q']], [['p','p'],['p','q']]),
 'prodab':([['p','p','q']], [['a','b'],['a','q']]),
 'R3':    ([['p','p','q']], [['p','q','q']]),
 'I3':    ([['q','q'],['p','q','q']], [['p','q'],['p','q','q']]),
 'u2v_u2':([['p','p','q'],['p','p']], [['p','q','q','q']]),
}
def build(groups, sym):
    W=[]; y=[]
    for g in groups:
        vs=[sym[s] for s in g]; W+=vs
        r=(0,0,0,0)
        for x in vs: r=vadd(r,x)
        y.append(r)
    return W,y
st=Counter(); t0=time.time(); ce=[]
NAMES=sys.argv[2].split(',') if len(sys.argv)>2 else list(T)
for name,(GA,GB) in [(k,T[k]) for k in NAMES]:
  for (WR,yR) in lib:
    symvals=sorted(set([u,v]+WR+[fa]))
    for p in symvals:
      for q in symvals:
        if q==p: continue
        sym={'p':p,'q':q,'a':fa,'b':fb}
        WA,yA=build(GA,sym); WB,yB=build(GB,sym)
        A=Interval(WR+WA,yR+yA); B=Interval(WR+WB,yR+yB)
        if A.coincidence_free and B.coincidence_free: continue
        if not (hyp_weak(A) and hyp_weak(B)): continue
        st[name,'tested']+=1
        iso = len(A.Z)==len(B.Z) and find_iso(A,B) is not None
        sp = conj_equiv(conj_data2(A,'P',True),conj_data2(B,'P',True)) if (iso or (len(A.Z)==len(B.Z) and sorted(A.rank)==sorted(B.rank))) else False
        if iso: st[name,'iso']+=1
        if iso and not sp:
            st[name,'SPRIME_CE_=>']+=1; ce.append(('=>',name,len(A.Z),A.W,A.y,B.W,B.y))
            print("S' => CE",name,len(A.Z),A.W,A.y,"|",B.W,B.y,flush=True)
        if sp and not iso:
            st[name,'SPRIME_CE_<=']+=1; ce.append(('<=',name,len(A.Z),A.W,A.y,B.W,B.y))
            print("S' <= CE",name,len(A.Z),A.W,A.y,"|",B.W,B.y,flush=True)
  print(name,dict((k[1],c) for k,c in st.items() if k[0]==name),round(time.time()-t0,1),flush=True)
print("TOTALS tested",sum(c for k,c in st.items() if k[1]=="tested"),"iso",sum(c for k,c in st.items() if k[1]=="iso"),"S'-unexplained",sum(c for k,c in st.items() if str(k[1]).startswith("SPRIME")))
bad=[r for r in REWRITE_LOG if not r[5]]
print("rewrites",len(REWRITE_LOG),"not iso",len(bad)); [print(" BAD",r[:5]) for r in bad[:5]]
print("P-split but not product",len(SANITY['p_split_not_product']))

from pc_summary import summary, summary2
summary("mutate.py")
summary2("mutate.py")
