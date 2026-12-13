"""Second, separately written implementation of the symbolic local computation (Lemmas O and T).

Written from the definitions in NOTES.md (sections 1.1, 7.1, 7.2 with the ANS-175 corrections, 7.3,
7.8) and NOT importing gen.py, sym.py, local.py, smodel.py or phaseC.py.  Differences in design:
  * numbers are class Num: a dict-free coefficient tuple in SLOT coordinates (r_0..r_{k-1}, s) plus a
    constant; every operation other than +, -, integer multiples and oracle comparisons raises
    (no bool, no hash, no int, no index, no float, no ordering by key);
  * the oracle works in slot coordinates and uses combinations of up to 4 pattern/nonnegativity forms
    with multipliers in {-2,-1,1,2} (sym.py: up to 3 forms, parameter basis);
  * the order is implemented as "exists an onto map with exact blue sums, red capacities and flag
    absorption" by enumerating maps target-block by target-block;
  * no memoization of comparisons on symbolic values.
The concrete mode (plain ints) of the same code is used for cross-checks against brute force.
"""
import itertools

class Undecided(Exception):
    pass

def trunc(v, C):
    return -C if v < -C else (C if v > C else v)

# ---------------------------------------------------------------- types (slot coordinates)
def type_forms(k):
    """list of (coefficient vector over (r_0..r_{k-1}, s), which truncation constant 'd' or 's')"""
    if k == 3:
        return [((1, 0, 0, 0), 'd'), ((0, 1, 0, 0), 'd'), ((0, 0, 1, 0), 'd'),
                ((-1, 1, 0, 0), 'd'), ((0, -1, 1, 0), 'd'), ((-1, 0, 1, 0), 'd'),
                ((0, 0, 0, 1), 's'), ((-1, 1, 0, -1), 's'), ((0, -1, 1, -1), 's'), ((-1, 0, 1, -1), 's')]
    if k == 2:
        return [((1, 0, 0), 'd'), ((0, 1, 0), 'd'), ((0, 0, 1), 's')]
    return [((1, 0), 'd'), ((0, 1), 's')]

def type_of(k, f, r, s, Cd, Cs):
    vals = list(r) + [s]
    obs = tuple(trunc(sum(c*v for c, v in zip(vec, vals)), Cd if w == 'd' else Cs) for vec, w in type_forms(k))
    return (k, f, obs)

_REP = {}
def representations(k, target):
    """all ways target = sum m_t * F_t over <= 4 generators (type forms and nonnegativity facts),
    m_t in {-2,-1,1,2}; generators indexed 0..len-1 (forms first)"""
    key = (k, target)
    if key in _REP: return _REP[key]
    n = k + 1
    gens = [vec for vec, w in type_forms(k)]
    # nonnegativity facts: D: r0, r1-r0, r2-r1, s >= 0 ; J: r0, r1, s ; U: r0, s
    if k == 3: gens += [(1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, 0, 1)]
    else: gens += [tuple(1 if u == i else 0 for u in range(n)) for i in range(n)]
    out = []
    if all(c == 0 for c in target): out.append(())
    for m in range(1, 5):
        for idx in itertools.combinations(range(len(gens)), m):
            for mult in itertools.product((-2, -1, 1, 2), repeat=m):
                if all(sum(mu*gens[i][u] for i, mu in zip(idx, mult)) == target[u] for u in range(n)):
                    out.append(tuple(zip(idx, mult)))
    _REP[key] = out
    return out

class Oracle:
    def __init__(self, typ, Cd, Cs):
        k, f, obs = typ
        self.k = k
        self.iv = []
        for (vec, w), v in zip(type_forms(k), obs):
            C = Cd if w == 'd' else Cs
            self.iv.append((None if v <= -C else v, None if v >= C else v))
        self.iv += [(0, None)] * (4 if k == 3 else k + 1)   # nonnegativity generators
        self.memo = {}
    def range_of(self, coeffs, const):
        if coeffs not in self.memo:
            lo_b = hi_b = None
            for rep in representations(self.k, coeffs):
                lo = hi = 0
                for i, mu in rep:
                    a, b = self.iv[i]
                    if mu < 0: a, b = b, a
                    lo = None if (lo is None or a is None) else lo + mu*a
                    hi = None if (hi is None or b is None) else hi + mu*b
                if lo is not None: lo_b = lo if lo_b is None else max(lo_b, lo)
                if hi is not None: hi_b = hi if hi_b is None else min(hi_b, hi)
            self.memo[coeffs] = (lo_b, hi_b)
        lo, hi = self.memo[coeffs]
        return (None if lo is None else lo + const), (None if hi is None else hi + const)

class Num:
    __slots__ = ('c', 'k', 'O')
    def __init__(self, c, k, O): self.c, self.k, self.O = tuple(c), k, O
    @staticmethod
    def _parts(o, n):
        if isinstance(o, Num): return o.c, o.k
        if isinstance(o, int) and not isinstance(o, bool): return (0,)*n, o
        raise TypeError('Num combined with %r' % type(o))
    def __add__(self, o):
        c, k = Num._parts(o, len(self.c)); return Num([x + y for x, y in zip(self.c, c)], self.k + k, self.O)
    __radd__ = __add__
    def __neg__(self): return Num([-x for x in self.c], -self.k, self.O)
    def __sub__(self, o):
        c, k = Num._parts(o, len(self.c)); return Num([x - y for x, y in zip(self.c, c)], self.k - k, self.O)
    def __rsub__(self, o): return (-self) + o
    def _ge0(self):
        lo, hi = self.O.range_of(self.c, self.k)
        if lo is not None and lo >= 0: return True
        if hi is not None and hi < 0: return False
        raise Undecided((self.c, self.k, lo, hi))
    def __ge__(self, o): return (self - o)._ge0()
    def __le__(self, o): return (o - self)._ge0() if isinstance(o, Num) else (-(self - o))._ge0()
    def __gt__(self, o): return (self - o - 1)._ge0()
    def __lt__(self, o): return (-(self - o) - 1)._ge0()
    def __eq__(self, o):
        d = self - o
        lo, hi = self.O.range_of(d.c, d.k)
        if lo == 0 and hi == 0: return True
        if (lo is not None and lo > 0) or (hi is not None and hi < 0): return False
        raise Undecided((d.c, d.k, lo, hi))
    def __ne__(self, o): return not self.__eq__(o)
    __hash__ = None
    def __bool__(self): raise TypeError('Num has no truth value')
    def __int__(self): raise TypeError('Num is not an int')
    def __index__(self): raise TypeError('Num is not an index')
    def __float__(self): raise TypeError('Num is not a float')

def sym_state(typ, Cd, Cs):
    k = typ[0]
    O = Oracle(typ, Cd, Cs)
    n = k + 1
    r = [Num([1 if u == i else 0 for u in range(n)], 0, O) for i in range(k)]
    s = Num([1 if u == k else 0 for u in range(n)], 0, O)
    return r, s

def tr_num(v, C):
    """truncation of a (symbolic) number; decided or Undecided"""
    if not isinstance(v, Num): return trunc(v, C)
    lo, hi = v.O.range_of(v.c, v.k)
    if lo is not None and lo >= C: return C
    if hi is not None and hi <= -C: return -C
    if lo is not None and lo == hi: return lo
    raise Undecided(('trunc', v.c, v.k, lo, hi, C))

# ---------------------------------------------------------------- elements and the order
# an element is (blocks, f) with blocks a list of (red value, blue count)

BLUES = {3: [1, 1, 1], 2: [2, 1], 1: [3]}

def leq(X, Y):
    """X <= Y in S_infinity (section 1.1): onto map of blocks with exact blue sums, red capacity,
    and flag absorption (target with spare >= 2) when the flag disappears"""
    BX, fx = X; BY, fy = Y
    n, m = len(BX), len(BY)
    if m > n: return False
    def rec(i, assign):
        if i == n:
            if len(set(assign)) != m: return False
            for j in range(m):
                if sum(BX[t][1] for t in range(n) if assign[t] == j) != BY[j][1]: return False
            spare = []
            for j in range(m):
                tot = 0
                for t in range(n):
                    if assign[t] == j: tot = tot + BX[t][0]
                d = BY[j][0] - tot
                if d < 0: return False
                spare.append(d)
            if fx == 1 and fy == 0:
                return any(d >= 2 for d in spare)
            return True
        for j in range(m):
            if rec(i + 1, assign + [j]): return True
        return False
    return rec(0, [])

def in_S(Bf, base_w, a):
    """support conditions and weight <= a (all numbers may be symbolic)"""
    B, f = Bf
    w = 2*f
    for v, c in B: w = w + v
    if w > a: return False
    for v, c in B:
        if c == 3 and v == 0: return False
    ones = 0
    for v, c in B:
        if c == 1 and v == 1: ones += 1
    return ones <= 1

def equal_el(X, Y):
    (BX, fx), (BY, fy) = X, Y
    if fx != fy or len(BX) != len(BY): return False
    for perm in itertools.permutations(range(len(BY))):
        if all(BX[i][1] == BY[perm[i]][1] for i in range(len(BX))) and \
           all(BX[i][0] == BY[perm[i]][0] for i in range(len(BX))):
            return True
    return False

# ---------------------------------------------------------------- relative elements, moves (spec 7.8.2)
class State:
    def __init__(self, r, blues, f, s):
        self.r, self.blues, self.f, self.s = r, blues, f, s
        a = s + 2*f
        for v in r: a = a + v
        self.a = a
    def base(self):
        return (tuple(((i,), 0) for i in range(len(self.r))), self.f)
    def concrete(self, rel):
        blocks, f = rel
        B = []
        for T, e in blocks:
            v = e
            for i in T: v = v + self.r[i]
            B.append((v, sum(self.blues[i] for i in T)))
        return (B, f)
    def moves(self, rel):
        blocks, f = rel
        n = len(blocks)
        gen = []
        for b in range(n):
            T, e = blocks[b]
            nb = list(blocks); nb[b] = (T, e + 1); gen.append((('R', b), (tuple(sorted(nb)), f)))
            if f == 1:
                nb = list(blocks); nb[b] = (T, e + 2); gen.append((('A', b), (tuple(sorted(nb)), 0)))
        if f == 0:
            gen.append((('F',), (blocks, 1)))
        for b in range(n):
            for b2 in range(b + 1, n):
                (T, e), (T2, e2) = blocks[b], blocks[b2]
                nb = [blocks[t] for t in range(n) if t != b and t != b2] + [(tuple(sorted(T + T2)), e + e2)]
                gen.append((('M', b, b2), (tuple(sorted(nb)), f)))
        kept = []
        for d, rl in gen:
            el = self.concrete(rl)
            if not in_S(el, None, self.a): continue
            if any(equal_el(el, el2) for d2, rl2, el2 in kept): continue
            kept.append((d, rl, el))
        return kept
    def near_top(self):
        return self.s + self.f + len(self.r) - 1 <= 2

# ---------------------------------------------------------------- Lemma U candidates (as corrected)
SHAPES = [(3,), (2, 1), (1, 1, 1)]

def onto_maps(src_blues, tgt):
    n, m = len(src_blues), len(tgt)
    for mp in itertools.product(range(m), repeat=n):
        if set(mp) != set(range(m)): continue
        if all(sum(src_blues[i] for i in range(n) if mp[i] == j) == tgt[j] for j in range(m)):
            yield mp

def candidates(U, V, a):
    (BU, fu), (BV, fv) = U, V
    out = []
    for shape in SHAPES:
        if len(shape) > min(len(BU), len(BV)): continue
        for su in onto_maps([c for v, c in BU], shape):
            for sv in onto_maps([c for v, c in BV], shape):
                for fy in (0, 1):
                    du_opts = [None] if fu == 0 else ((['flag'] if fy == 1 else []) + list(range(len(shape))))
                    dv_opts = [None] if fv == 0 else ((['flag'] if fy == 1 else []) + list(range(len(shape))))
                    for du in du_opts:
                        for dv in dv_opts:
                            l = []
                            for j in range(len(shape)):
                                lu = 2 if du == j else 0
                                for i in range(len(BU)):
                                    if su[i] == j: lu = lu + BU[i][0]
                                lv = 2 if dv == j else 0
                                for i in range(len(BV)):
                                    if sv[i] == j: lv = lv + BV[i][0]
                                l.append(lu if lu >= lv else lv)
                            for vals in valid_minimal(l, shape):
                                Y = ([(vals[j], shape[j]) for j in range(len(shape))], fy)
                                if in_S(Y, None, a): out.append(Y)
    return out

def valid_minimal(l, shape):
    if shape == (3,):
        return [[l[0] + 1 if l[0] == 0 else l[0]]]
    if shape == (2, 1):
        return [list(l)]
    I = [j for j in range(3) if l[j] == 1]
    if len(I) <= 1: return [list(l)]
    res = []
    for keep in I:
        res.append([(2 if (j in I and j != keep) else l[j]) for j in range(3)])
    return res

# ---------------------------------------------------------------- signature (p1..p4) and transitions
def signature(st):
    if st.near_top(): return ('near_top',)
    atoms = st.moves(st.base())
    covs = [st.moves(rl) for d, rl, el in atoms]
    p1 = tuple(d for d, rl, el in atoms)
    p2 = tuple(tuple(d for d, rl, el in cv) for cv in covs)
    p3 = tuple(tuple(tuple(leq(ak, z) for d, rl, z in covs[j]) for j in range(len(atoms)))
               for dk, rk, ak in atoms)
    p4 = []
    for i in range(len(atoms)):
        for j in range(len(atoms)):
            if i == j: continue
            vecs = set()
            for c in candidates(atoms[i][2], atoms[j][2], st.a):
                vecs.add(tuple(leq(z, c) for d, rl, z in covs[j]))
            p4.append(tuple(sorted(vecs)))
    return (p1, p2, p3, tuple(p4))

def child_state(st, el):
    """the atom el = (blocks, f) as a state of its own: canonical slots, own slack"""
    B, f = el
    if len(B) == 3:
        order = [0, 1, 2]
        for i in range(3):                   # selection sort with decided comparisons
            for j in range(i + 1, 3):
                if B[order[j]][0] < B[order[i]][0]: order[i], order[j] = order[j], order[i]
        slots = [B[t] for t in order]
    elif len(B) == 2:
        slots = [b for b in B if b[1] == 2] + [b for b in B if b[1] == 1]
    else:
        slots = list(B)
    w = 2*f
    for v, c in B: w = w + v
    return State([v for v, c in slots], [c for v, c in slots], f, st.a - w)

def child_type(cs, Cd, Cs):
    k = len(cs.r)
    vals = list(cs.r) + [cs.s]
    obs = []
    for vec, w in type_forms(k):
        v = 0
        for co, x in zip(vec, vals):
            if co == 1: v = v + x
            elif co == -1: v = v - x
        obs.append(tr_num(v, Cd if w == 'd' else Cs))
    return (k, cs.f, tuple(obs))

def transitions(st, Cd, Cs):
    if st.near_top(): return 'near_top'
    out = []
    for d, rl, el in st.moves(st.base()):
        covs = st.moves(rl)
        cs = child_state(st, el)
        own = cs.moves(cs.base())
        trans = []
        for d2, rl2, z in covs:
            hits = [d3 for d3, rl3, z3 in own if equal_el(z, z3)]
            if len(hits) != 1: raise RuntimeError('translation not unique')
            trans.append(hits[0])
        out.append((d, tuple(d2 for d2, rl2, z in covs), child_type(cs, Cd, Cs), tuple(trans)))
    return tuple(out)
