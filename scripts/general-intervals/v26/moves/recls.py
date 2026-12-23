"""repeat step 5.1: replace every unfaithful integer form among the kept groups by a faithful one and split all groups again by group-preserving isomorphisms"""
import pickle,sys
from fix18_util import st
from strict import *; from runpairs import colored
p,q=int(sys.argv[1]),int(sys.argv[2])
K=pickle.load(open('inputs/keep.pkl','rb'));split=[];n=bad=0;hist=[]
for gi,(k,v) in enumerate(sorted(K.items(),key=str)):
    if gi%q!=p: continue
    cl=[]
    for h,W,y in v:
        if W is None: continue
        n+=1
        try: P=Diag(W,y)
        except NotFaithful: bad+=1;P=Diag(*integer(st(h),6))
        P=colored(P)
        for c in cl:
            if isos(c[0],P,1): c.append(P);break
        else: cl.append([P])
    if len(cl)>1: split.append((len(cl[0].__getitem__(0).fib),[len(c) for c in cl]))
print('part',p,'forms',n,'unfaithful',bad,'groups that split',len(split),sorted(split))
