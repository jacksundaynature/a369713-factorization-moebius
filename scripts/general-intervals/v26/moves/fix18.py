"""repair the class lists of the 18 intervals: every member faithful and of the listed type; selected members use the repairs of ANS-352 (results18.json)"""
import pickle,json
from lib import *; from strict import *
K=pickle.load(open('inputs/keep.pkl','rb'));H={(W,y):h for v in K.values() for h,W,y in v if W}
rows={l.split('|')[1]:l.strip().split('|')[7] for l in open('inputs/cand2.txt')}
L=pickle.load(open('inputs/L18_first.pkl','rb'));C=json.load(open('inputs/results18.json'))
def st(h):
    f,n=rows[h].split(':');n=int(n)
    for i,l in enumerate(open('inputs/rank6_states/'+f+'.txt'),1):
        if i==n: return l
out=[];nrep=0;ok=0
for idx,(k,n,cl,z) in enumerate(L):
    new=[]
    for ci,c in enumerate(cl):
        cc=[]
        for j,(W,y) in enumerate(c):
            h=H[W,y]
            try: Diag(W,y);bad=False
            except NotFaithful as e: bad=str(e)
            if bad:
                nrep+=1
                if j==0: side=C[idx]['ab'[ci]];W1,y1=T(side['W']),T(side['y']);src='ANS-352'
                else: W1,y1=integer(st(h),6);src='own'
                print(n,'class',ci,'member',j,bad,'->',src,W1,y1);W,y=W1,y1
            P=Diag(W,y);t=typehash([stateline(P)],6)[0]
            assert t[0]==h and int(t[3])==n,(n,ci,j,t,h);ok+=1;cc.append((W,y))
        new.append(cc)
    out.append((k,n,new,z))
pickle.dump(out,open('L18.pkl','wb'));print('repaired',nrep,'type hash agrees',ok)
