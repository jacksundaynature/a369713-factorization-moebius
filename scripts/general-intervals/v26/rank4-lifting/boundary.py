"""Recompute the boundary table of ANS-351 Section 3.2 independently.

For each source family T_i, enumerate all order isomorphisms gamma of the proper
ideal (down T_i minus T_i) onto down-closed subsets of U (target colours unbounded:
atoms may take new colours), up to renaming of target colours (new colours are
numbered in order of first appearance).  For each, B = gamma(boundary of T_i); list all
rank-four families F with LC(F) <= B (star if equal).  Compare with the table in
ANS-351 after canonical renaming of colours.
"""
from itertools import permutations
from core import subfamilies, lower_covers, upper_covers, rank

a, b, c = 0, 1, 2


def fam(*groups):
    return tuple(sorted(tuple(sorted(g)) for g in groups))


def L(s):
    """parse 'aa,aaab' -> family over ints"""
    return fam(*[tuple('abcdef'.index(ch) for ch in g) for g in s.split(',')])


SOURCES = {
    'T1': L('aa,aaab'), 'T2': L('aa,aabb'), 'T3': L('aa,aabc'), 'T4': L('aaa,aab'),
    'T5': L('aab,aab'), 'T6': L('aab,aac'), 'T7': L('aab,abb'),
}

# ANS-351 table: (source, row) -> (B, candidates, starred)
TABLE = [
    ('T1', 1, 'aa,aa,ab|aa,aaa|aa,aab|aaab', ['aa,aaab*', 'aaa,aaa']),
    ('T1', 2, 'aa,aa,ab|aa,aab|aaaa|aaab', []),
    ('T1', 3, 'aa,aaa|aa,aab|aaa,ab|aaab', ['aaa,aaa', 'aaa,aab']),
    ('T1', 4, 'aa,aab|aaa,ab|aaaa|aaab', ['aaaab*']),
    ('T2', 1, 'aa,aa,bb|aa,aab|aa,ab,ab|aa,abb|aabb', ['aa,aabb*']),
    ('T2', 2, 'aa,ab,ab|aa,abb|aaa,bb|aaab|aabb', []),
    ('T3', 1, 'aa,aa,bc|aa,aab|aa,aac|aa,ab,ac|aa,abc|aabc', ['aa,aabc*']),
    ('T3', 2, 'aa,ab,ac|aa,abc|aaa,bc|aaab|aaac|aabc', []),
    ('T4', 1, 'aa,aa,ab|aa,aaa|aaab', ['aaa,aaa']),
    ('T4', 2, 'aa,aa,ab|aaaa|aaab', []),
    ('T4', 3, 'aa,aaa|aa,aab|aaa,ab', ['aaa,aaa', 'aaa,aab*']),
    ('T4', 4, 'aa,aab|aaa,ab|aaaa', []),
    ('T5', 1, 'aa,aab|aab,ab', ['aab,aab*']),
    ('T5', 2, 'aaab|aab,ab', []),
]
for T in ('T6', 'T7'):
    TABLE += [
        (T, 1, 'aa,aab|aa,aac|aab,ac|aac,ab', ['aab,aac*']),
        (T, 2, 'aa,abb|aab,ab|aab,bb|ab,abb', ['aab,abb*']),
        (T, 3, 'aaab|aaac|aab,ac|aac,ab', []),
    ]


def canon_set(fams):
    """canonical form of a set of families up to renaming colours"""
    cols = sorted({v for f in fams for g in f for v in g})
    best = None
    for perm in permutations(range(len(cols))):
        m = dict(zip(cols, perm))
        img = tuple(sorted(tuple(sorted(tuple(sorted(m[v] for v in g)) for g in f)) for f in fams))
        if best is None or img < best:
            best = img
    return best


def canon_pair(B, cands):
    cols = sorted({v for f in B for g in f for v in g} | {v for f in cands for g in f for v in g})
    best = None
    for perm in permutations(range(len(cols))):
        m = dict(zip(cols, perm))
        ren = lambda f: tuple(sorted(tuple(sorted(m[v] for v in g)) for g in f))
        img = (tuple(sorted(ren(f) for f in B)), tuple(sorted(ren(f) for f in cands)))
        if best is None or img < best:
            best = img
    return best


def proper_ideal(T):
    parts = [subfamilies(g) for g in T]
    acc = {()}
    for S in parts:
        acc = {tuple(sorted(x + s)) for x in acc for s in S}
    acc.discard(T)
    acc.discard(())
    return sorted(acc, key=lambda f: (rank(f), f))


def embeddings(T):
    elems = proper_ideal(T)
    LC = {f: lower_covers(f) - {()} for f in elems}
    out = []
    gamma = {}
    used = set()

    def rec(k, ncol):
        if k == len(elems):
            out.append(dict(gamma))
            return
        f = elems[k]
        if rank(f) == 1:
            opts = set()
            cols = list(range(ncol))
            for i in cols:
                for j in cols:
                    if i <= j:
                        opts.add(((i, j), ncol))
                opts.add(((i, ncol), ncol + 1))
            opts.add(((ncol, ncol), ncol + 1))
            opts.add(((ncol, ncol + 1), ncol + 2))
            for pair, nc in sorted(opts):
                z = (pair,)
                if z in used:
                    continue
                gamma[f] = z
                used.add(z)
                rec(k + 1, nc)
                used.discard(z)
                del gamma[f]
        else:
            want = frozenset(gamma[h] for h in LC[f])
            cands = set()
            for h in LC[f]:
                for z in upper_covers(gamma[h], range(ncol)):
                    if rank(z) == rank(f):
                        cands.add(z)
            for z in sorted(cands):
                if z in used:
                    continue
                if frozenset(lower_covers(z) - {()}) != want:
                    continue
                gamma[f] = z
                used.add(z)
                rec(k + 1, ncol)
                used.discard(z)
                del gamma[f]
    rec(0, 0)
    return out


def candidates(B):
    cols = {v for f in B for g in f for v in g}
    out = set()
    Bs = set(B)
    for f in B:
        for z in upper_covers(f, cols):
            if rank(z) == 4 and lower_covers(z) <= Bs:
                out.add(z)
    return out


def show(f):
    return ','.join(''.join('abcdef'[v] for v in g) for g in f)


def main():
    table = {}
    for (T, row, Bs, cs) in TABLE:
        B = [L(x) for x in Bs.split('|')]
        cands = [L(x.rstrip('*')) for x in cs]
        stars = [L(x.rstrip('*')) for x in cs if x.endswith('*')]
        # check stars against definition
        for s in stars:
            assert set(lower_covers(s)) == set(B), (T, row)
        table.setdefault(T, set()).add(canon_pair(B, cands))
    allok = True
    tot_emb = 0
    tot_rows = 0
    for T, src in SOURCES.items():
        embs = embeddings(src)
        bd = lower_covers(src)
        rows = {}
        for g in embs:
            B = [g[h] for h in bd]
            cands = candidates(B)
            key = canon_pair(B, sorted(cands))
            rows[key] = (B, cands)
        mine = set(rows)
        ok = (mine == table[T])
        allok &= ok
        tot_emb += len(embs)
        tot_rows += len(rows)
        print(f"{T} = [{show(src)}]: {len(embs)} embeddings, {len(rows)} distinct boundaries; "
              f"matches ANS-351 table: {ok}")
        for key, (B, cands) in sorted(rows.items()):
            Bc, Cc = key
            star = [show(f) + ('*' if set(lower_covers(f)) == set(Bc) else '') for f in Cc]
            print("    B =", ' | '.join(show(f) for f in Bc), "   candidates:", ', '.join(star) or 'none')
        if not ok:
            print("   missing from mine:", table[T] - mine)
            print("   extra in mine:", mine - table[T])
    print("total embeddings", tot_emb, "total rows", tot_rows, "ALL MATCH" if allok else "MISMATCH")


if __name__ == '__main__':
    main()
