"""Standalone certificate checker. Python standard library only.
IDs are sorted by decreasing block count, then lexicographic vector partitions.
All assertions are proof obligations: run normally (never with python -O).
"""
import gzip, itertools, json, pathlib, sys, time
from functools import lru_cache
from collections import defaultdict
if not __debug__:
    raise SystemExit('FAIL: assertions must be enabled; do not use python -O')
ROOT = pathlib.Path(__file__).resolve().parents[1]
def read(name):
    opener = gzip.open if name.endswith('.gz') else open
    with opener(ROOT / 'certificates' / name, 'rt') as stream:
        return json.load(stream)
@lru_cache(None)
def poset(shape):
    """A partition is a sorted multiset of nonzero nonnegative vectors.
    Enumerate precisely the multisets whose vector sum is shape. Binary merges
    are covers: any grouping into fewer blocks factors into such merges.
    """
    elements = []
    def visit(left, minimum, blocks):
        if not any(left):
            elements.append(tuple(blocks))
            return
        for block in itertools.product(*(range(n + 1) for n in left)):
            if any(block) and block >= minimum:
                rest = tuple(a - b for a, b in zip(left, block))
                visit(rest, block, blocks + [block])
    visit(shape, (0,) * len(shape), [])
    elements.sort(key=lambda x: (-len(x), x))
    index = {x: i for i, x in enumerate(elements)}
    covers = [set() for x in elements]
    for i, x in enumerate(elements):
        for a in range(len(x)):
            for b in range(a + 1, len(x)):
                merged = tuple(s + t for s, t in zip(x[a], x[b]))
                y = tuple(sorted([v for k, v in enumerate(x) if k not in (a,b)] + [merged]))
                covers[i].add(index[y])
    up = [{i} for i in range(len(elements))]
    for i in reversed(range(len(elements))):
        for j in covers[i]:
            up[i].update(up[j])
    return elements, covers, up
def brute(x, y):
    """Literal exhaustive assignments of source blocks to target bins.
    Only nonnegativity and exchange of identical remaining bins prune branches;
    there is no merge closure, memoized order, or certificate input here.
    """
    if len(x) < len(y):
        return False
    if len(x) == len(y):
        return x == y
    source = sorted(x, key=lambda b: (sum(b), b), reverse=True)
    def assign(k, bins):
        if k == len(source):
            return all(not any(b) for b in bins)
        block = source[k]
        tried = set()
        for j, target in enumerate(bins):
            if target not in tried and all(a <= b for a, b in zip(block, target)):
                tried.add(target)
                rest = tuple(b - a for a, b in zip(block, target))
                if assign(k + 1, bins[:j] + [rest] + bins[j+1:]):
                    return True
        return False
    return assign(0, list(y))
def core_shapes(mass):
    # Ordinary integer partitions with every part at least two, including ().
    def parts(n, minimum=2):
        if n == 0: yield ()
        for a in range(minimum, n + 1):
            for rest in parts(n - a, a): yield (a,) + rest
    shapes = [tuple(reversed(p)) for n in range(mass + 1) for p in parts(n)]
    return sorted(shapes, key=lambda s: (sum(s), s))
def mobius(up):
    values = [0] * len(up)
    values[0] = 1
    for j in range(1, len(up)):
        values[j] = -sum(values[i] for i in range(j) if j in up[i])
    return values[-1]
def check_sanity():
    data = read('sanity.json')
    assert [tuple(row['shape']) for row in data] == core_shapes(9)
    comparisons = 0
    for row in data:
        elements, covers, up = poset(tuple(row['shape']))
        literal = [set() for x in elements]
        for i, x in enumerate(elements):
            for j, y in enumerate(elements):
                if brute(x, y):
                    literal[i].add(j)
                comparisons += 1
        assert literal == up
        assert (len(elements), sum(map(len, literal)), mobius(literal)) == (row['elements'], row['pairs'], row['mu'])
    return {'shapes': len(data), 'ordered_comparisons': comparisons}
# These functions use only poset(), read(), ROOT, gzip, and json from verify.py.
def check_rao(name, shape):
    data = read(name)
    assert tuple(data['shape']) == shape and data['exists'] and not data['dual']
    elements, covers, up = poset(tuple(data['shape']))
    records = {}
    for x, required, order in data['records']:
        key = (x, frozenset(required))
        assert key not in records and len(required) == len(key[1])
        assert 0 <= x < len(elements) and key[1] <= covers[x]
        records[key] = order
    checked = set()
    def visit(x, required):
        key = (x, frozenset(required))
        if key in checked:
            return
        order = records[key]
        assert len(order) == len(covers[x]) and set(order) == covers[x]
        assert set(order[:len(required)]) == set(required)
        earlier = set()
        for a in order:
            # Exactly the atoms over a that lie above an earlier atom of x.
            forced = covers[a] & earlier
            witnesses = set().union(*(up[z] for z in forced))
            # BW axiom 2, quantified over every common upper bound.
            assert up[a] & earlier <= witnesses
            visit(a, forced)
            earlier.update(up[a])
        checked.add(key)
    visit(0, set())
    assert checked == set(records)
    return {'elements': len(elements), 'recursive_records': len(checked)}
def check_shell(name):
    with gzip.open(ROOT / 'certificates' / name, 'rt') as stream:
        header = json.loads(next(stream))
        assert header['shape'] == [3, 3, 3]
        assert header['encoding'] == 'rank-local-base256'
        elements, covers, up = poset(tuple(header['shape']))
        d = sum(header['shape']) - 2
        layers = [[i for i, p in enumerate(elements) if len(p) == d+2-r]
                  for r in range(1, d+1)]
        assert all(len(layer) < 256 for layer in layers)
        ways = [0] * len(elements)
        ways[-1] = 1
        for x in reversed(range(len(elements)-1)):
            ways[x] = sum(ways[a] for a in covers[x])
        masks = [255 << (8*r) for r in range(d)]
        seen = set()
        count = 0
        histogram = [0] * (d+1)
        for line in stream:
            facet = json.loads(line)
            assert isinstance(facet, int) and 0 <= facet < (1 << (8*d))
            digits = [(facet >> (8*r)) & 255 for r in range(d)]
            assert all(1 <= v <= len(layer) for v, layer in zip(digits, layers))
            chain = [0] + [layer[v-1] for v, layer in zip(digits, layers)] + [len(elements)-1]
            assert all(b in covers[a] for a, b in zip(chain, chain[1:]))
            restriction = 0
            for mask in masks:
                if facet & ~mask in seen:
                    restriction |= facet & mask
            # The old intersection is pure of codimension one iff this face
            # is new. A first facet has empty restriction and no old faces.
            assert restriction not in seen
            histogram[sum(bool(restriction & m) for m in masks)] += 1
            faces = [0]
            for mask in masks:
                vertex = facet & mask
                faces += [face | vertex for face in faces]
            seen.update(faces)
            count += 1
        # New restriction also excludes duplicate facets; the path count then
        # proves completeness without trusting the certificate's facet count.
        assert count == ways[0] == header['facets']
    return {'facets': count, 'faces': len(seen), 'restriction_sizes': histogram}
def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit
def beat_order(vertices, up, down):
    # A unique greatest lower or least upper point gives a homotopy deletion.
    while vertices:
        for v in bit_indices(vertices):
            lo = down[v] & vertices & ~(1 << v)
            hi = up[v] & vertices & ~(1 << v)
            if any(lo & ~down[w] == 0 for w in bit_indices(lo)) or any(hi & ~up[w] == 0 for w in bit_indices(hi)):
                vertices ^= 1 << v
                break
        else:
            break
    ids = list(bit_indices(vertices))
    return tuple(sum(1 << j for j,w in enumerate(ids) if w != v and up[v] >> w & 1) for v in ids)
def field_rank(columns, prime):
    pivots = {}
    for column in columns:
        column = {i:a % prime for i,a in column.items() if a % prime}
        while column:
            i = max(column)
            if i not in pivots:
                inv = pow(column[i], -1, prime)
                pivots[i] = {j:a * inv % prime for j,a in column.items()}
                break
            factor = column[i]
            for j,a in pivots[i].items():
                value = (column.get(j,0) - factor * a) % prime
                if value: column[j] = value
                elif j in column: del column[j]
    return len(pivots)
def check_rational_positive():
    totals = []
    for shape in [(8,3),(4,4),(4,2,2)]:
        data = read('rational-positive-'+'-'.join(map(str,shape))+'.json')
        assert tuple(data['shape']) == shape and data['prime'] == 1009
        es, covers, closure = poset(shape)
        up = [sum(1 << j for j in row) for row in closure]
        down = [sum(1 << i for i in range(len(es)) if j in closure[i]) for j in range(len(es))]
        records = {tuple(row['order']):row for row in data['cores']}
        assert len(records) == len(data['cores'])
        verified = {}; count = 0
        for u in range(len(es)):
            for v in bit_indices(up[u] & ~(1 << u)):
                count += 1; top = len(es[u])-len(es[v])-2
                order = beat_order(up[u] & down[v] & ~((1 << u)|(1 << v)), up, down)
                if order not in verified:
                    matrices = morse_integer(order)
                    dims = list(map(len,matrices))
                    ranks = [field_rank(matrix.values(),1009) for matrix in matrices] + [0]
                    assert (dims,ranks) == (records[order]['dimensions'],records[order]['ranks'])
                    verified[order] = dims,ranks
                dims,ranks = verified[order]
                assert all(n-ranks[k]-ranks[k+1] == 0 for k,n in enumerate(dims) if k-1 < top)
        assert set(verified) == set(records)
        assert (len(es),count) == (data['elements'],data['strict_intervals'])
        totals.append((shape,count,len(verified)))
    return totals
def morse_integer(order):
    # Rank slots encode each face injectively; comparable vertices use distinct
    # slots. Toggle faces in vertex order, including the empty face.
    ranks=[0]*len(order)
    for v,U in enumerate(order):
        for w in bit_indices(U):ranks[w]=max(ranks[w],ranks[v]+1)
    layers=[[] for _ in range(max(ranks,default=-1)+1)]
    for v,r in enumerate(ranks):layers[r].append(v)
    codes=[0]*len(order);masks=[0]*len(order);slots=[];shift=0
    for layer in layers:
        width=len(layer).bit_length();mask=((1<<width)-1)<<shift
        slots.append((shift,mask,layer))
        for i,v in enumerate(layer):codes[v]=(i+1)<<shift;masks[v]=mask
        shift+=width
    def faces(face):
        return [layer[((face&mask)>>shift)-1] for shift,mask,layer in slots if face&mask]
    active={0}
    def extend(face,v):
        active.add(face)
        for w in bit_indices(order[v]):extend(face|codes[w],w)
    for v in range(len(order)):extend(codes[v],v)
    extend=None  # Release the recursive closure retaining the large face set.
    lower={};upper=set()
    # This matching is acyclic: the earliest pivot in a directed cycle could
    # not be removed by an unmatched edge. All incidence pivots are units.
    for v in range(len(order)):
        mask=masks[v];code=codes[v]
        for face in list(active):
            if not face&mask and face|code in active:
                active.remove(face);active.remove(face|code)
                lower[face]=v;upper.add(face|code)
    @lru_cache(None)
    def project(face):
        # Eliminate a matched pair using its signed boundary relation over Z.
        if face in upper:return {}
        if face not in lower:return {face:1}
        v=lower[face];coface=face|codes[v];vs=faces(coface)
        pivot=(-1)**vs.index(v);result={}
        for j,w in enumerate(vs):
            if w==v:continue
            for k,b in project(coface^codes[w]).items():
                value=result.get(k,0)-pivot*((-1)**j)*b
                if value:result[k]=value
                else:result.pop(k,None)
        return result
    critical=defaultdict(list)
    for face in active:critical[len(faces(face))].append(face)
    critical=[sorted(critical[k]) for k in range(max(critical,default=0)+1)]
    active.clear()  # Release its hash table before computing projected chains.
    mats=[{f:{} for f in critical[0]}]
    for fs in critical[1:]:
        mat={}
        for face in fs:
            col={}
            for j,v in enumerate(faces(face)):
                for row,b in project(face^codes[v]).items():
                    value=col.get(row,0)+((-1)**j)*b
                    if value:col[row]=value
                    else:col.pop(row,None)
            mat[face]=col
        mats.append(mat)
    project.cache_clear()
    project=None  # Break the recursive closure cycle, releasing matching tables.
    return mats
def contract(matrices, operations):
    """A checked unit Schur complement is an integral chain contraction."""
    for k,c,r in operations:
        assert all(type(x) is int for x in (k,c,r)) and 1<=k<len(matrices)
        pivot=matrices[k][c];a=pivot[r];assert abs(a)==1
        for j,col in matrices[k].items():
            if j==c or r not in col:continue
            b=col[r]
            for s,t in pivot.items():
                value=col.get(s,0)-b*a*t
                if value:col[s]=value
                else:col.pop(s,None)
        del matrices[k][c];del matrices[k-1][r]
        if k+1<len(matrices):
            for col in matrices[k+1].values():col.pop(c,None)

def check_obstruction(name,degree,group):
    data=read('obstruction_'+name+'.json.gz')
    assert data['shape']==list(map(int,name.split('_')))
    assert data['degree']==degree and data['homology']==list(group)
    elements,covers,up=poset(tuple(data['shape']))
    # Bind the certificate to the stated endpoints, not merely some interval.
    shape=tuple(data['shape']); lower=elements[0]; upper=(shape,)
    if degree==3:
        upper=tuple(tuple(x) for x in {'4_4':[(2,2)]*2,'4_2_2':[(2,1,1)]*2,'2_2_2_2':[(1,1,1,1)]*2,'8_2':[(4,1)]*2,'15':[(7,),(8,)]}[name])
    if name=='8_2':lower=tuple(sorted([(1,0)]*4+[(2,0)]*2+[(0,1)]*2))
    if name=='15':lower=tuple((i,) for i in [1,1,1,2,2,2,3,3])
    if name=='9_2':
        lower=tuple(sorted([(1,0),(2,0),(2,0),(3,0),(0,1),(1,1)]));upper=tuple(sorted([(4,0),(2,1),(3,1)]))
    assert tuple(map(tuple,data['u']))==lower and tuple(map(tuple,data['v']))==upper
    u=elements.index(tuple(map(tuple,data['u'])));v=elements.index(tuple(map(tuple,data['v'])))
    assert v in up[u] and u!=v
    assert degree<len(elements[u])-len(elements[v])-2
    vertices={x for x in up[u] if x not in (u,v) and v in up[x]}
    for x,w in data['beat']:
        assert x in vertices and w in vertices-{x}
        lo={y for y in vertices-{x} if x in up[y]};hi=up[x]&vertices-{x}
        assert (w in lo and all(w in up[y] for y in lo)) or (w in hi and hi<=up[w])
        vertices.remove(x)
    vs=sorted(vertices)
    order=tuple(sum(1<<j for j,w in enumerate(vs) if w!=x and w in up[x]) for x in vs)
    matrices=morse_integer(order)
    assert list(map(len,matrices))==data['dimensions']
    contract(matrices,data['cancellations'])
    assert [[[c,sorted(map(list,col.items()))] for c,col in sorted(mat.items())] for mat in matrices]==data['residual']
    k=degree+1;free,torsion=group
    assert len(matrices[k])==free+torsion
    assert all(not col for i,mat in enumerate(matrices) if i!=k+1 for col in mat.values())
    incoming=matrices[k+1]
    if torsion:
        assert all(a%2==0 for col in incoming.values() for a in col.values())
        quotient=[{r:{} for r in matrices[k]},{c:{r:a//2 for r,a in col.items()} for c,col in incoming.items()}]
        contract(quotient,data['smith'])
        assert len(data['smith'])==torsion and all(not col for mat in quotient for col in mat.values())
    else:assert all(not col for col in incoming.values())
    witness=data['witness']
    for field in ('cycle','chain','cocycle'):
        pairs=witness[field]
        assert all(type(i) is int and type(a) is int for i,a in pairs) and len(dict(pairs))==len(pairs)
    assert witness['multiple']==(2 if torsion else 0)
    z=dict(witness['cycle']);c=dict(witness['chain']);phi=dict(witness['cocycle'])
    assert set(z)<=matrices[k].keys() and set(c)<=incoming.keys() and set(phi)<=matrices[k].keys()
    dz={}
    for j,b in c.items():
        for r,a in incoming[j].items():dz[r]=dz.get(r,0)+a*b
    assert {r:a for r,a in dz.items() if a}=={r:2*a for r,a in z.items()} if torsion else not dz
    modulus=2 if torsion else 0
    pair=sum(phi.get(r,0)*a for r,a in z.items())
    assert pair%2==1 if modulus else pair==1
    for col in incoming.values():
        pair=sum(phi.get(r,0)*a for r,a in col.items())
        assert pair%2==0 if modulus else pair==0
    # The only possible nonzero residual boundary is d_(degree+1),
    # with exactly `torsion` Smith factors 2, as proved above. Compute
    # every augmented group, rather than only the designated witness.
    ranks=[0]*len(matrices)
    ranks[k+1]=torsion
    complete={}
    for i,mat in enumerate(matrices):
        outgoing=ranks[i]
        incoming_rank=ranks[i+1] if i+1<len(ranks) else 0
        free_rank=len(mat)-outgoing-incoming_rank
        factors=[2]*torsion if i==k else []
        assert free_rank>=0
        if free_rank or factors:
            complete[i-1]=(free_rank,factors)
    expected={
        '4_4':{3:(0,[2])},
        '4_2_2':{3:(0,[2,2]),4:(4,[])},
        '2_2_2_2':{3:(0,[2]*6),4:(15,[])},
        '8_2':{3:(0,[2]),4:(6,[])},
        '15':{3:(1,[]),4:(23,[])},
        '9_2':{0:(1,[]),1:(2,[])},
        '5_4':{5:(1,[]),6:(14,[])},
        '5_2_2':{5:(6,[]),6:(84,[])},
        '4_3_2':{5:(1,[]),6:(143,[])},
        '3_2_2_2':{5:(9,[]),6:(840,[])},
    }
    assert complete==expected[name], (name,complete,expected[name])
    return {'shape':data['shape'],'complete_reduced_integral_homology':complete}

def proposition(number):
    if number == 'P1':
        return [check_obstruction(n,3,g) for n,g in [('4_4',(0,1)),('4_2_2',(0,2)),('2_2_2_2',(0,6)),('8_2',(0,1)),('15',(1,0))]]
    if number == 'P2':
        return [check_rao('rao_14.json',(14,)),check_rao('rao_7_3.json',(7,3)),check_shell('shell_3_3_3.jsonl.gz')]
    if number == 'P3':
        negative = [check_obstruction(n,d,(r,0)) for n,d,r in [('15',3,1),('9_2',0,1),('5_4',5,1),('5_2_2',5,6),('4_3_2',5,1),('3_2_2_2',5,9)]]
        return {'negative':negative,'positive':check_rational_positive()}
    if number == 'P4':
        return [check_rao('rao_'+'_'.join(map(str,s))+'.json',s) for s in [(14,),(7,3),(3,3,2)]]
    return check_sanity()

def main():
    requested = sys.argv[1:] or ['P1','P2','P3','P4','P5']
    if not set(requested) <= {'P1','P2','P3','P4','P5'}:
        raise SystemExit('Usage: verify.py [P1 P2 P3 P4 P5]')
    failed = False
    for number in requested:
        start = time.perf_counter()
        try:
            result = proposition(number)
            print('PASS',number,f'{time.perf_counter()-start:.3f}s',json.dumps(result),flush=True)
        except Exception as error:
            failed = True
            print('FAIL',number,f'{time.perf_counter()-start:.3f}s',repr(error),flush=True)
    return int(failed)

if __name__ == '__main__':
    sys.exit(main())
