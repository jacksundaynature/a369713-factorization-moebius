# cross-presentation isomorphisms: for each row (signature), all isomorphisms rep -> d preserve the actual marks
import sys,pickle,time
exec(open('r2chk.py').read().split("part,np_")[0])
part,np_=map(int,sys.argv[1:3]);T0=time.time()
keep=pickle.load(open('r2keep_0.pkl','rb'))+pickle.load(open('r2keep_1.pkl','rb'))
rows=sorted({r for r,_,_,_ in keep});C=Counter();bad=[]
for i,row in enumerate(rows):
    if i%np_!=part: continue
    L=[(W,y) for r,s,W,y in keep if r==row];d0=Diag(*L[0]);m0=marks(d0)
    for W,y in L:
        d=Diag(W,y);m=marks(d)
        F=isos(d0.Puc,d.Puc,d0.Prk,d.Prk)
        ok=all(al[m0[t]]==m[al[t]] for al in F for t in m0)
        C[(row,len(F)>0,ok)]+=1
        if not F or not ok: bad.append((row,W,y,len(F),ok))
for kk,v in sorted(C.items(),key=str): print(v,kk)
print('exceptions',len(bad),bad[:5],'%.0fs'%(time.time()-T0))
