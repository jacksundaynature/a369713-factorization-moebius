"""Definition-based vector partition orders and exact RAO decisions.

Written for REQ-198 without reading any REQ-196 program.
All arithmetic and decisions are exact. Memory/time guards apply per process.
"""
import functools
import itertools
import json
import resource
import signal
import time
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / 'REQ-196'
START = time.monotonic()
def guard(*_):
    if time.monotonic()-START > 1080:
        raise TimeoutError('18 minute guard')
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform!='darwin':
        rss*=1024
    if rss > 3000 * 1024**2:
        raise MemoryError('3 GB resident memory guard')
signal.signal(signal.SIGALRM, guard)
signal.setitimer(signal.ITIMER_REAL, 5, 5)


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def mask(xs):
    out = 0
    for x in xs:
        out |= 1 << x
    return out


def popcount(s):
    return bin(s).count('1')


@functools.lru_cache(None)
def partitions(total, minimum=None):
    if not any(total):
        return ((),)
    if minimum is None:
        minimum = (0,) * len(total)
    out = []
    for b in itertools.product(*(range(x + 1) for x in total)):
        if not any(b) or b < minimum:
            continue
        remain = tuple(x-y for x,y in zip(total,b))
        for tail in partitions(remain,b):
            out.append((b,)+tail)
    return tuple(out)


class Poset:
    def __init__(self, shape):
        self.shape = tuple(shape)
        self.nodes = sorted(partitions(self.shape), key=lambda p: (-len(p),p))
        self.index = {p:i for i,p in enumerate(self.nodes)}
        self.rank = [sum(shape)-len(p) for p in self.nodes]
        n = len(self.nodes)
        self.down = [0]*n
        # Independently refine every target block occurrence, then take multiset union.
        for j,p in enumerate(self.nodes):
            lower = {()}
            for b in p:
                lower = {tuple(sorted(a+c)) for a in lower for c in partitions(b)}
            self.down[j] = mask(self.index[q] for q in lower)
        self.up = [0]*n
        for j,lower in enumerate(self.down):
            for i in bits(lower):
                self.up[i] |= 1 << j
        self.covers = [mask(j for j in bits(self.up[i]) if self.rank[j]==self.rank[i]+1) for i in range(n)]
        self.lowercovers = [mask(j for j in bits(self.down[i]) if self.rank[j]==self.rank[i]-1) for i in range(n)]
        self.bottom, self.top = 0,n-1
        self.strict_intervals = sum(popcount(s)-1 for s in self.up)

    def interval(self,lo,hi,dual=False):
        inside = self.up[lo] & self.down[hi]
        return Order(self,inside,hi if dual else lo,lo if dual else hi,dual)


class Order:
    def __init__(self,p,inside,bottom,top,dual=False):
        self.p,self.inside,self.bottom,self.top,self.dual = p,inside,bottom,top,dual
        self.up = [(s & inside) for s in (p.down if dual else p.up)]
        self.cov = [(s & inside) for s in (p.lowercovers if dual else p.covers)]

    def extension(self,a,earlier):
        """Return the exact prefix forced in the child, and condition (ii)."""
        prior_upper = 0
        for b in bits(earlier):
            prior_upper |= self.up[b]
        first = self.cov[a] & prior_upper
        witnesses = 0
        for z in bits(first):
            witnesses |= self.up[z]
        return first, not (self.up[a] & prior_upper & ~witnesses)


class Solver:
    def __init__(self,order):
        self.o = order
        self.memo = {}
        self.dead = {}
        self.attempts = 0

    def solve(self,x=None,first=0):
        if x is None:
            x = self.o.bottom
        key = x,first
        if key in self.memo:
            return self.memo[key]
        atoms = self.o.cov[x]
        assert first & ~atoms == 0
        dead = set()
        def visit(used):
            if used == atoms:
                return ()
            if used in dead:
                return None
            candidates = (first & ~used) or (atoms & ~used)
            for a in bits(candidates):
                self.attempts += 1
                forced, ok = self.o.extension(a,used)
                if not ok or self.solve(a,forced) is None:
                    continue
                tail = visit(used | (1 << a))
                if tail is not None:
                    return (a,)+tail
            dead.add(used)
            return None
        answer = visit(0)
        self.memo[key] = answer
        if answer is None:
            self.dead[key] = dead
        return answer

    def certificate(self):
        return {'positive':[{'x':x,'first':list(bits(f)),'order':list(a)} for (x,f),a in self.memo.items() if a is not None],
                'negative':[{'x':x,'first':list(bits(f)),'dead_prefixes':[list(bits(s)) for s in sorted(d)]} for (x,f),d in self.dead.items()]}


def verify_positive(o,records,root=None):
    table = {}
    for rec in records:
        key = rec['x'],mask(rec['first'])
        assert key not in table
        table[key] = tuple(rec['order'])
    checked = set()
    def check(x,f):
        if (x,f) in checked:
            return
        seq = table[x,f]
        assert len(seq) == len(set(seq)) and mask(seq)==o.cov[x]
        assert mask(seq[:popcount(f)])==f
        for j,a in enumerate(seq):
            # Literal quantified RAO axiom, independently of Solver.extension.
            previous = seq[:j]
            childfirst = mask(z for z in bits(o.cov[a]) if any(o.up[b] >> z & 1 for b in previous))
            for b in previous:
                for y in bits(o.up[a] & o.up[b]):
                    assert any(o.up[z] >> y & 1 for z in bits(childfirst)), (x,a,b,y)
            check(a,childfirst)
        checked.add((x,f))
    for x,f in table:
        check(x,f)
    if root is not False:
        check(o.bottom if root is None else root,0)
    return len(checked)


def verify_negative(o,records,root=None):
    table = {(r['x'],mask(r['first'])):{mask(s) for s in r['dead_prefixes']} for r in records}
    assert len(table)==len(records)
    checked = set()
    visiting = set()
    edges = 0
    def check(x,f):
        nonlocal edges
        if (x,f) in checked:
            return
        assert (x,f) not in visiting
        visiting.add((x,f))
        atoms = o.cov[x]
        assert not f & ~atoms
        failed = table[x,f]
        assert 0 in failed and atoms not in failed
        for used in failed:
            assert not used & ~atoms
            assert not (used & ~f) or not (f & ~used)
            candidates = (f & ~used) or (atoms & ~used)
            for a in bits(candidates):
                edges += 1
                childfirst = mask(z for z in bits(o.cov[a]) if any(o.up[b] >> z & 1 for b in bits(used)))
                bad = False
                for b in bits(used):
                    for y in bits(o.up[a] & o.up[b]):
                        if not any(o.up[z] >> y & 1 for z in bits(childfirst)):
                            bad = True
                            break
                    if bad:
                        break
                if bad:
                    continue
                if (a,childfirst) in table:
                    check(a,childfirst)
                else:
                    assert used | (1 << a) in failed, (x,f,used,a)
        visiting.remove((x,f))
        checked.add((x,f))
    for x,f in table:
        check(x,f)
    check(o.bottom if root is None else root,0)
    return {'states':len(checked),'dead_prefixes':sum(map(len,table.values())),'extensions':edges}


def translate(records,mapping):
    out = []
    for r in records:
        s = {'x':mapping[r['x']], 'first':[mapping[i] for i in r['first']]}
        if 'order' in r:
            s['order'] = [mapping[i] for i in r['order']]
        else:
            s['dead_prefixes'] = [[mapping[i] for i in row] for row in r['dead_prefixes']]
        out.append(s)
    return out


def audit_certificates():
    results=[]
    pool={}
    for path in sorted(DATA.glob('rao_*.json')):
        d=json.loads(path.read_text())
        if 'partitions' not in d:
            continue
        start=time.monotonic()
        shape=tuple(d['shape'])
        if shape not in pool:
            pool[shape]=Poset(shape)
        p=pool[shape]
        supplied=[tuple(tuple(b) for b in part) for part in d['partitions']]
        assert len(set(supplied))==len(p.nodes) and set(supplied)==set(p.nodes)
        mapping={i:p.index[part] for i,part in enumerate(supplied)}
        o=p.interval(p.bottom,p.top,d['dual'])
        root=mapping[d['negative_root']] if 'negative_root' in d else o.bottom
        result={'file':path.name,'shape':shape,'dual':d['dual'],'elements':len(p.nodes),'strict_intervals':p.strict_intervals}
        if 'certificate' in d:
            result['positive_states']=verify_positive(o,translate(d['certificate'],mapping),root)
        else:
            result.update(verify_negative(o,translate(d['negative_certificate'],mapping),root))
        result['seconds']=time.monotonic()-start
        results.append(result)
        print(json.dumps(result),flush=True)
    (ROOT/'certificate_audit.json').write_text(json.dumps(results,indent=2))


if __name__=='__main__':
    audit_certificates()
