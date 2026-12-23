"""different presentations: group all pairs found by mark353 by an interval invariant, compare Q through one isomorphism each"""
import glob,threading;from mark353 import *
def main():
    ps=sorted({p for f in glob.glob('out/mark353_*.pkl') for p in pickle.load(open(f,'rb'))},key=str);G=defaultdict(list);st=Counter();t0=time.time()
    for W,y in ps:
        Rs=reals(W,y);G[(len(W),len(Rs),T(T(map(len,R)) for R in Rs))].append((W,y,Rs))
    print(len(ps),"pairs; groups of size>1:",[len(g) for g in G.values() if len(g)>1],flush=True)
    byLev=defaultdict(list)
    for g in G.values():
        for W,y,Rs in g[:4]:
            if time.time()-t0>float(sys.argv[1]): st['skipped (time)']+=1;continue
            A=X(W,y,Rs);k=(tuple(map(len,A.lev)),T(Counter(A.colors().values()).items()))
            for B in byLev[k][:2]:
                b=next(isos(A,B,1),None)
                if not b: st['not isomorphic']+=1;continue
                if {b[t] for t in A.marks}!=set(B.marks): st['VIOLATION Delta set']+=1;continue
                st['different presentations, moved %d'%len(moved(A,B,b))]+=1;st['same Q %s'%correct(A,B,b,st)]+=1
            byLev[k].append(A)
    print(dict(st),"interval types",len(byLev),round(time.time()-t0))
sys.setrecursionlimit(200000);threading.stack_size(512<<20);th=threading.Thread(target=main);th.start();th.join()
