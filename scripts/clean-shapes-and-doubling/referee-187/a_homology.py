import json, sys, time, collections
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from a_posets import bits

class Complex:
    def __init__(self):
        self.b={}; self.c={}; self.dim={}; self.label={}; self.next=0; self.pivots=collections.Counter()
    def add(self,dim,b,label):
        i=self.next; self.next+=1
        self.b[i]=dict(b); self.c[i]=set(); self.dim[i]=dim; self.label[i]=label
        for r,v in b.items():
            assert v
            self.c[r].add(i)
        return i
    def cancel(self,r,h):
        pivot=self.b[h][r]; assert abs(pivot)==1
        db=self.b[h]
        affected=list(self.c[r]-{h})
        for j in affected:
            col=self.b[j]; q=col[r]*pivot
            for s,v in db.items():
                new=col.get(s,0)-q*v
                if new:
                    if s not in col:self.c[s].add(j)
                    col[s]=new
                else:
                    if s in col: del col[s]; self.c[s].discard(j)
        for s in list(self.b[r]): self.c[s].remove(r)
        for j in list(self.c[h]):
            del self.b[j][h]
        for s in db: self.c[s].remove(h)
        self.pivots[self.dim[h]]+=1
        for x in (r,h):
            del self.b[x],self.c[x],self.dim[x],self.label[x]
        return affected
    def simplify(self,eligible=None):
        queue=collections.deque(self.b if eligible is None else eligible)
        while queue:
            h=queue.popleft()
            if h not in self.b:continue
            opts=[r for r,v in self.b[h].items() if abs(v)==1 and (eligible is None or self.label[r]==self.label[h])]
            if not opts:continue
            r=min(opts,key=lambda r:len(self.c[r]))
            queue.extend(self.cancel(r,h))
    def square(self):
        for j,col in self.b.items():
            sq={}
            for r,a in col.items():
                for s,b in self.b[r].items():sq[s]=sq.get(s,0)+a*b
            assert not any(sq.values()),(j,sq)
    def homology(self):
        self.simplify(); self.square()
        groups=collections.defaultdict(list)
        for i,d in self.dim.items():groups[d].append(i)
        ranks={};tors={}; matrices={}
        for d,cols in sorted(groups.items()):
            rows=groups.get(d-1,[]); ri={x:i for i,x in enumerate(rows)}
            mat=sp.zeros(len(rows),len(cols))
            for j,c in enumerate(cols):
                for r,v in self.b[c].items():mat[ri[r],j]=v
            if rows and cols:
                s=smith_normal_form(mat,domain=ZZ); diagonal=[abs(int(s[i,i])) for i in range(min(s.shape)) if s[i,i]]
            else: diagonal=[]
            ranks[d]=len(diagonal); tors[d-1]=[v for v in diagonal if v>1]
            matrices[d]=dict(rows=len(rows),cols=len(cols),smith_nonzero=diagonal)
        result={}
        for d,cols in groups.items():
            rank=len(cols)-ranks.get(d,0)-ranks.get(d+1,0); tor=tors.get(d,[])
            if rank or tor:result[d]=dict(rank=rank,torsion=tor)
        return result,matrices

def filtered(data):
    up=list(map(int,data['up'])); down=list(map(int,data['down'])); active=int(data['active']);
    C=Complex(); empty=C.add(-1,{},-1)
    for x in bits(active):
        lo=down[x]&active
        below=[g for g in C.b if C.label[g]==-1 or (lo>>C.label[g])&1]
        copies={g:C.add(C.dim[g]+1,{},x) for g in below}
        for g,h in copies.items():
            col={g:1}
            for r,v in C.b[g].items():col[copies[r]]=-v
            C.b[h]=col
            for r in col:C.c[r].add(h)
        C.simplify(list(copies.values()))
    C.square()
    size=len(C.b)
    h,m=C.homology()
    return dict(homology=h,residual_matrices=m,constructed=C.next,filtered_remaining=size,pivots=dict(C.pivots))

def direct(data):
    up=list(map(int,data['up'])); active=int(data['active']); C=Complex(); C.add(-1,{},-1)
    previous={():0}; f=[]
    for dim in range(len(data['result']['fvector'])):
        current={}
        for face in previous:
            candidates=active if not face else (up[face[-1]]&active)
            for x in bits(candidates):
                s=face+(x,)
                bd={previous[s[:i]+s[i+1:]]:(-1)**i for i in range(len(s))}
                current[s]=C.add(dim,bd,0)
        f.append(len(current));previous=current
    C.square(); h,m=C.homology()
    return dict(homology=h,residual_matrices=m,constructed=C.next,fvector=f,pivots=dict(C.pivots))

if __name__=='__main__':
    mode=sys.argv[1]
    for key in sys.argv[2:]:
        t=time.monotonic();data=json.load(open('a_poset_'+key+'.json'));result=(direct if mode=='direct' else filtered)(data)
        result.update(mode=mode,shape=data['result']['shape'],seconds=time.monotonic()-t)
        with open('a_homology_'+mode+'_'+key+'.json','w') as f:json.dump(result,f)
        print(json.dumps(result),flush=True)
