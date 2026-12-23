"""moves.md, Lemma 33.17: V = union of >=2 blocks (units, or all copies of a single pair), classes of different blocks not overlapping, V satisfies (U1).  Is (U2) satisfied?  Pairs of the rank-seven census.  Also V={tt,ttt} with (U1).  Control: single class T2/T3a with (U1)."""
import pickle,time,random
from itertools import combinations
from combo import *
from testU2lib import U1
st=Counter();t0=time.time();S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(5).shuffle(S7);ex=[]
for g,P,res in S7:
    if time.time()-t0>50: break
    for W,y in P.values():
        D=Diag(W,y);S=Sys(D,frozenset());us=allunits(S);uset=set(us);st['pairs']+=1
        bl={u for u in us}|{(c,)*R.count(c) for R in D.R for c in R if len(c)==2}
        seen=set()
        for a,b in combinations(sorted(bl),2):
            if any(overlap(x,z) for x in a for z in b): continue
            V=T(a+b)
            if V in seen or not U1(D,V): continue
            seen.add(V);com=all(not Counter(V)-Counter(R) for R in D.R)
            st['union','units' if a in uset and b in uset else 'with non-unit block','common' if com else 'not common','big class' if max(map(len,V))>2 else 'pairs only','U2',V in uset]+=1
        for R in D.R:
            for c in set(R):
                if shape(c)in('T2','T3a') and U1(D,(c,)): st['control',(c,) in uset]+=1
                if len(c)==3 and len(set(c))==1 and c[:2] in R and U1(D,(c[:2],c)):
                    ok=T((c[:2],c)) in uset;st['tt,ttt',ok,'common' if all(c in Q for Q in D.R) else 'not common']+=1
for k,v in sorted(st.items(),key=str): print(k,v)
