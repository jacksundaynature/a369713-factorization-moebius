"""Independent integral order-complex computation by filtered cone reduction."""
import argparse
import collections
import heapq
import itertools
import json
import resource
import signal
import time


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def partitions(n, low=2):
    if n == 0:
        yield ()
    for a in range(low, n + 1):
        for tail in partitions(n-a, a):
            yield (a,) + tail


def make_poset(shape):
    r = len(shape)
    bottom = tuple(sorted(tuple(int(i == j) for j in range(r))
                          for i, m in enumerate(shape) for _ in range(m)))
    todo = [bottom]
    seen = {bottom}
    covers = {}
    for x in todo:
        ys = set()
        for i in range(len(x)):
            for j in range(i):
                z = tuple(x[i][k]+x[j][k] for k in range(r))
                y = tuple(sorted([v for k, v in enumerate(x) if k not in (i,j)] + [z]))
                ys.add(y)
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        covers[x] = ys
    elements = sorted(todo, key=lambda x: (-len(x), x))
    index = {x:i for i,x in enumerate(elements)}
    lower = [0]*len(elements)
    upper = [0]*len(elements)
    for i,x in enumerate(elements):
        for y in covers[x]:
            j = index[y]
            lower[j] |= lower[i] | (1 << i)
    for i in reversed(range(len(elements))):
        for y in covers[elements[i]]:
            j = index[y]
            upper[i] |= upper[j] | (1 << j)
    return elements, lower, upper


class Chain:
    def __init__(self):
        self.d = {}
        self.co = {}
        self.deg = {}
        self.label = {}
        self.next = 0
        self.cancelled = 0

    def add(self, degree, label, boundary):
        i = self.next
        self.next += 1
        self.d[i] = dict(boundary)
        self.co[i] = set()
        self.deg[i] = degree
        self.label[i] = label
        for j in boundary:
            assert j in self.d and self.deg[j] == degree-1
            self.co[j].add(i)
        return i

    def setentry(self, c, r, value):
        if value:
            self.d[c][r] = value
            self.co[r].add(c)
        else:
            self.d[c].pop(r, None)
            self.co[r].discard(c)

    def reduce(self, allowed=None):
        heap = []
        versions = {}
        def eligible(a,b):
            return allowed is None or (a in allowed and b in allowed)
        def enqueue(b):
            versions[b] = versions.get(b,0)+1
            candidates = []
            for a,v in self.d[b].items():
                if abs(v)==1 and eligible(a,b):
                    candidates.append((len(self.co[a]),a))
            if candidates:
                size,a = min(candidates)
                heapq.heappush(heap,(len(self.d[b])*size,b,a,versions[b]))
        for b in (list(self.d) if allowed is None else sorted(allowed)):
            enqueue(b)
        while heap:
            _,b,a,version = heapq.heappop(heap)
            if b not in self.d or version != versions.get(b):
                continue
            if a not in self.d:
                enqueue(b)
                continue
            u = self.d[b].get(a,0)
            if abs(u)!=1:
                enqueue(b)
                continue
            pivot = self.d[b].copy()
            changed = list(self.co[a]-{b})
            for c in changed:
                factor = self.d[c][a]*u
                for r,v in pivot.items():
                    self.setentry(c,r,self.d[c].get(r,0)-factor*v)
            # Delete the two generators after the elementary basis change.
            higher = list(self.co[b])
            for c in higher:
                self.setentry(c,b,0)
            for r in list(self.d[b]):
                self.co[r].discard(b)
            for r in list(self.d[a]):
                self.co[r].discard(a)
            for z in (a,b):
                del self.d[z],self.co[z],self.deg[z],self.label[z]
            self.cancelled += 1
            for c in changed+higher:
                enqueue(c)
            if self.cancelled%1000==0:
                if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 4_800_000_000:
                    raise MemoryError('Conservative resident-memory budget reached')
                if len(heap)>8*len(self.d)+1000:
                    heap[:] = [z for z in heap if z[1] in self.d and z[3]==versions.get(z[1])]
                    heapq.heapify(heap)
        return self

    def check(self):
        for c,bd in self.d.items():
            z = collections.defaultdict(int)
            for b,v in bd.items():
                assert self.deg[b]+1 == self.deg[c]
                assert c in self.co[b]
                for a,w in self.d[b].items():
                    z[a] += v*w
            assert all(v==0 for v in z.values()), (c,z)
        for a,cs in self.co.items():
            assert cs == {c for c in cs if a in self.d[c]}

    def homology(self):
        from sympy import Matrix, ZZ
        from sympy.matrices.normalforms import smith_normal_form
        self.check()
        self.reduce()
        self.check()
        groups = collections.defaultdict(list)
        for g in self.d:
            groups[self.deg[g]].append(g)
        ranks, torsion, residual = {}, {}, {}
        for k,cols in sorted(groups.items()):
            rows = groups.get(k-1,[])
            rid = {x:i for i,x in enumerate(rows)}
            livecols = [x for x in cols if self.d[x]]
            liverows = sorted({r for x in livecols for r in self.d[x]})
            rid = {x:i for i,x in enumerate(liverows)}
            if livecols:
                mat = Matrix(len(liverows),len(livecols),lambda i,j: self.d[livecols[j]].get(liverows[i],0))
                snf = smith_normal_form(mat,domain=ZZ)
                diag = [abs(int(snf[i,i])) for i in range(min(snf.shape)) if snf[i,i]]
            else:
                diag = []
            ranks[k] = len(diag)
            torsion[k-1] = [x for x in diag if x>1]
            residual[k] = {'rows':len(liverows),'cols':len(livecols),'diagonal':diag}
        result = {}
        for k in sorted(groups):
            rank = len(groups[k])-ranks.get(k,0)-ranks.get(k+1,0)
            ts = torsion.get(k,[])
            assert rank>=0
            if rank or ts:
                result[k] = {'rank':rank,'torsion':ts}
        return result, residual


def filtered_complex(elements, lower, proper=None, check_each=False, chain_factory=Chain):
    if proper is None:
        proper = list(range(1,len(elements)-1))
    C = chain_factory()
    C.add(-1,-1,{})
    bylabel = {-1:[0]}
    peaks = [1,0]
    for x in proper:
        labels = [-1] + list(bits(lower[x]))
        old = [g for y in labels for g in bylabel.get(y,[]) if g in C.d]
        old.sort(key=lambda g:(C.deg[g],g))
        copies = {}
        for g in old:
            bd = {g:1}
            for h,v in C.d[g].items():
                bd[copies[h]] = -v
            copies[g] = C.add(C.deg[g]+1,x,bd)
        new = set(copies.values())
        peaks[0] = max(peaks[0],len(C.d))
        C.reduce(new)
        bylabel[x] = [g for g in new if g in C.d]
        peaks[1] = max(peaks[1],len(bylabel[x]))
        if check_each:
            C.check()
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 4_800_000_000:
            raise MemoryError('Conservative resident-memory budget reached')
    C.check()
    return C,peaks


def mobius(lower):
    mu = [1]
    for x in range(1,len(lower)):
        mu.append(-sum(mu[y] for y in bits(lower[x])))
    return mu[-1]


def beat_core(lower,upper):
    active = ((1<<len(lower))-1) ^ 1 ^ (1<<(len(lower)-1))
    removed = []
    changed = True
    while changed:
        changed = False
        for x in list(bits(active)):
            lo,up = lower[x]&active, upper[x]&active
            witness = None
            if lo:
                y = lo.bit_length()-1
                if lo & ~(lower[y]|(1<<y)) == 0:
                    witness = y
            if witness is None and up:
                y = (up&-up).bit_length()-1
                if up & ~(upper[y]|(1<<y)) == 0:
                    witness = y
            if witness is not None:
                removed.append((x,witness))
                active ^= 1<<x
                changed = True
    return list(bits(active)),removed


def direct_complex(vertices,lower):
    C = Chain()
    empty = C.add(-1,-1,{})
    faces = {():empty}
    layers = [[()]]
    vset = sum(1<<v for v in vertices)
    while layers[-1]:
        nxt=[]
        for face in layers[-1]:
            available = vset if not face else lower[face[0]]&vset
            for v in bits(available):
                f = (v,)+face
                bd = {faces[f[:i]+f[i+1:]]:(-1)**i for i in range(len(f))}
                faces[f] = C.add(len(f)-1,v,bd)
                nxt.append(f)
        layers.append(nxt)
    return C, [len(x) for x in layers[:-1]]


def run(shape, direct=False, beat_first=False):
    started = time.monotonic()
    E,L,U = make_poset(shape)
    core,removed = beat_core(L,U) if beat_first else (None,[])
    C,peaks = filtered_complex(E,L,core)
    compact = collections.Counter(C.deg.values())
    hom,residual = C.homology()
    mu = mobius(L)
    assert sum((-1)**k*v['rank'] for k,v in hom.items()) == mu
    result = dict(shape=shape,n=sum(shape),poset_size=len(E),mu=mu,homology=hom,
                  compact_cells=dict(compact),peak_generators=peaks,smith=residual,
                  seconds=time.monotonic()-started, rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if beat_first:
        result['beat_first']=dict(core_vertices=len(core),deletions=len(removed))
    if direct:
        core,removed = beat_core(L,U)
        D,fvec = direct_complex(core,L)
        h2,_ = D.homology()
        assert hom==h2,(shape,hom,h2)
        result['direct'] = dict(core_vertices=len(core),beats=len(removed),augmented_f_vector=fvec)
    result['seconds']=time.monotonic()-started
    result['rss']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--shape')
    p.add_argument('--max-n',type=int)
    p.add_argument('--direct',action='store_true')
    p.add_argument('--beat-first',action='store_true')
    p.add_argument('--out',default='results185.jsonl')
    args=p.parse_args()
    shapes = [tuple(map(int,args.shape.split(',')))] if args.shape else [s for n in range(2,args.max_n+1) for s in partitions(n)]
    for s in shapes:
        signal.alarm(840)
        result=run(s,args.direct,args.beat_first)
        signal.alarm(0)
        line=json.dumps(result,sort_keys=True)
        with open(args.out,'a') as f:
            f.write(line+'\n')
        print(line,flush=True)
