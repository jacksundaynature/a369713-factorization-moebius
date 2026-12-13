"""Independent symbolic extension of the REQ-176 mathematical routines.

Block canonicalization is by descending blue count then red count.  Red
values of unequal-blue blocks need never be compared.  Sets of candidates
use only syntactic affine keys: semantic duplicates may remain, which is
harmless when the final output is a set of Boolean downsets.
"""
from itertools import combinations, product
from functools import lru_cache
from exact import Aff


def element(blocks, flag):
    return tuple(sorted(blocks, key=lambda rc: (-rc[1], rc[0]))), flag


def syntactic(x):
    return tuple((r.v, c) for r,c in x[0]), x[1]


def weight(x):
    return sum(r for r,c in x[0]) + 2*x[1]


def valid(x, a):
    b,f = x
    return (all(r >= 0 and (c != 3 or r != 0) for r,c in b)
            and sum(r == 1 for r,c in b if c == 1) <= 1
            and weight(x) <= a)


def same(x, y):
    return (x[1] == y[1] and len(x[0]) == len(y[0])
            and all(c == d and r == s for (r,c),(s,d) in zip(x[0],y[0])))


def base(x):
    return tuple(((i,),0) for i in range(len(x[0]))), x[1]


def concretize(x, rel):
    return element([(sum(x[0][i][0] for i in t)+e,
                     sum(x[0][i][1] for i in t)) for t,e in rel[0]], rel[1])


def moves_at(x, a, rel=None):
    if rel is None:
        rel = base(x)
    bs,flag = rel
    raw = []
    for i,(t,e) in enumerate(bs):
        for name,add,f in [('R',1,flag)] + ([('A',2,0)] if flag else []):
            b = list(bs)
            b[i] = t,e+add
            raw.append(((name,i),(tuple(sorted(b)),f)))
    if not flag:
        raw.append((('F',),(bs,1)))
    for i,j in combinations(range(len(bs)),2):
        b = [be for k,be in enumerate(bs) if k not in (i,j)]
        b.append((tuple(sorted(bs[i][0]+bs[j][0])),bs[i][1]+bs[j][1]))
        raw.append((('M',i,j),(tuple(sorted(b)),flag)))
    out = []
    for desc,z in raw:
        concrete = concretize(x,z)
        if valid(concrete,a) and not any(same(concrete,old) for _,_,old in out):
            out.append((desc,z,concrete))
    return out


@lru_cache(maxsize=None)
def maps(source, target):
    return tuple(assignment for assignment in product(range(len(target)),repeat=len(source))
                 if tuple(sum(c for i,c in enumerate(source) if assignment[i] == j)
                          for j in range(len(target))) == target)


class Local:
    def __init__(self, oracle):
        self.o = oracle
        k,f,_ = oracle.t
        ps = [Aff(oracle, tuple(int(i == j) for i in range(oracle.n))+(0,))
              for j in range(oracle.n)]
        if k == 3:
            r,g,h,s = ps
            reds,blues = [r,r+g,r+g+h],[1,1,1]
        else:
            reds,s = ps[:-1],ps[-1]
            blues = [2,1] if k == 2 else [3]
        self.x = element(zip(reds,blues),f)
        self.a = weight(self.x)+s
        self.order_cache = {}

    def leq(self, x, y):
        key = syntactic(x),syntactic(y)
        if key in self.order_cache:
            return self.order_cache[key]
        xb,xf = x
        yb,yf = y
        answer = False
        if len(xb) >= len(yb):
            for assignment in maps(tuple(c for r,c in xb),tuple(c for r,c in yb)):
                spare = [r-sum(xb[i][0] for i,dest in enumerate(assignment) if dest == j)
                         for j,(r,c) in enumerate(yb)]
                if all(v >= 0 for v in spare) and (not xf or yf or any(v >= 2 for v in spare)):
                    answer = True
                    break
        self.order_cache[key] = answer
        return answer

    def lower_vectors(self, x, shape, target_flag):
        out = {}
        for assignment in maps(tuple(c for r,c in x[0]),shape):
            reds = tuple(sum(x[0][i][0] for i,dest in enumerate(assignment) if dest == j)
                         for j in range(len(shape)))
            if not x[1] or target_flag:
                out[tuple(r.v for r in reds)] = reds
            if x[1]:
                for j in range(len(shape)):
                    rs = tuple(r+2*(i == j) for i,r in enumerate(reds))
                    out[tuple(r.v for r in rs)] = rs
        return list(out.values())

    def candidates(self, u, v):
        out = {}
        for shape in ((3,),(2,1),(1,1,1)):
            if len(shape) > min(len(u[0]),len(v[0])):
                continue
            for flag in (0,1):
                for ru in self.lower_vectors(u,shape,flag):
                    for rv in self.lower_vectors(v,shape,flag):
                        lower = tuple(max(r,s) for r,s in zip(ru,rv))
                        if shape == (3,):
                            repaired = [(max(lower[0],Aff.const(self.o,1)),)]
                        elif shape == (1,1,1) and sum(r == 1 for r in lower) > 1:
                            repaired = [tuple(Aff.const(self.o,2) if r == 1 and i != keep else r
                                              for i,r in enumerate(lower))
                                        for keep,r in enumerate(lower) if r == 1]
                        else:
                            repaired = [lower]
                        for rs in repaired:
                            z = element(zip(rs,shape),flag)
                            if valid(z,self.a):
                                out[syntactic(z)] = z
        return list(out.values())

    def signature(self):
        atoms = moves_at(self.x,self.a)
        covers = [moves_at(self.x,self.a,rel) for d,rel,z in atoms]
        p1 = tuple(d for d,rel,z in atoms)
        p2 = tuple(tuple(d for d,rel,z in row) for row in covers)
        p3 = tuple(tuple(tuple(self.leq(u,z) for d,rel,z in row) for row in covers)
                   for d,rel,u in atoms)
        candidates,p4 = {},[]
        for i,(_,_,u) in enumerate(atoms):
            for j,(_,_,v) in enumerate(atoms):
                if i == j:
                    continue
                pair = min(i,j),max(i,j)
                if pair not in candidates:
                    candidates[pair] = self.candidates(u,v)
                p4.append(tuple(sorted({tuple(self.leq(z,c) for d,rel,z in covers[j])
                                        for c in candidates[pair]})))
        return p1,p2,p3,tuple(p4)
