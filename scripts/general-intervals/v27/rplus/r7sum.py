"""summary of ../census/stage2.pkl: pairs not joined by a single (N*) or (B') among the isomorphisms tested"""
import pickle;from collections import Counter
S=pickle.load(open('../census/stage2.pkl','rb'));c=Counter();bad=[]
# the 11 sets of the original comparison whose two diagrams are not isomorphic (equal hash of the interval only)
NONISO={1888528,1891172,1891364,1898952,2679980,2698026,2698716,2698718,2703750,2704320,2787134}
for g,P,res in S:
    for k,v in res.items():
        if v==('gluing',): c['gluing']+=1;continue
        n,full,d=v
        if n==0: c['diagrams not isomorphic'+(' (one of the 11)' if k[0] in NONISO else ' NEW')]+=1;continue
        ns=any(x[:2]=='N*' for x in d);bp=any("B'" in x for x in d)
        c['N* and B\'' if ns and bp else 'N* only' if ns else "B' only" if bp else 'neither']+=1
        if not ns and not bp: bad.append((g,k,v))
print(len(S),'sets',dict(c));[print(b) for b in bad]
