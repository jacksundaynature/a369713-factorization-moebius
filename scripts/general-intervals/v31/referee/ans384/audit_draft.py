"""Audit the frozen Section 37 against the independent REQ-381 implementation.

Input tables and numerical presentations are parsed from the current manuscript.
The enumeration implementation is reused, not a third independent implementation.
"""
import re
import signal
import time
from pathlib import Path
from itertools import combinations
import independent as ind
import check_maps as maps

signal.alarm(58)
started = time.monotonic()
HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'ans381'
SOURCE = HERE.parents[4] / 'papers/general-intervals/moves.md'
lines = SOURCE.read_text()
lines = lines[lines.index('## A pair that needs a move (R)'):].splitlines()


def numbers(s):
    out = []
    for token in s.split(','):
        m = re.fullmatch(r'(\d+)(?:\^(\d+))?', token.strip())
        assert m, token
        out += [int(m[1])] * (int(m[2]) if m[2] else 1)
    return tuple(sorted(out))


def groups(s):
    return ind.family(numbers(t) for t in re.findall(r'\\lbrace(.*?)\\rbrace', s))


def cells(line):
    return [x.strip().replace('$', '') for x in line.strip('|').split('|')]


# Parse both displayed numerical presentations directly from the manuscript.
for ex, bounds in [('U1', (13, 35)), ('U2', (36, 80))]:
    text = '\n'.join(lines[bounds[0]-1:bounds[1]])
    for side in 'AB':
        w = re.search(r'W_' + side + r'=\\lbrace(.*?)\\rbrace', text)[1]
        y = re.search(r'y_' + side + r'=\\lbrace(.*?)\\rbrace', text)[1]
        parsed = (list(numbers(w)), list(numbers(y)))
        assert parsed == ind.DATA[ex+side], (ex, side, 'presentation changed')
        ind.DATA[ex+side] = parsed
        ind.build(ex+side)
        new = maps.read(ex+side)
        with (OLD / (ex+side+'.pickle')).open('rb') as stream:
            old = ind.pickle.load(stream)
        assert new == old, (ex, side, 'enumeration differs from REQ-381')
        print('PASS full enumeration equality with REQ-381:', ex+side, flush=True)

# Parse all realization lists that the new manuscript displays.
A1 = maps.read('U1A')
assert set(groups(lines[i]) for i in (16, 17)) == set(A1['rs'])
for side, line in [('A', lines[44]), ('B', lines[45])]:
    cs = cells(line)
    actual = maps.read('U2'+side)
    assert set(groups(c) for c in cs[1:]) == set(actual['rs'])
print('PASS all displayed realizations', flush=True)


def table_map(start, end):
    ma = {}
    pairs = []
    for line in lines[start-1:end]:
        if not line.startswith('| $'):
            continue
        cs = cells(line)
        for a, b in zip(cs[::2], cs[1::2]):
            a, b = numbers(a), numbers(b)
            assert len(a) == len(b)
            pairs.append((a, b))
        # Sorted classes above check class matches; build group maps in written order.
        for a, b in zip(cs[::2], cs[1::2]):
            aa = tuple(int(x) for x in a.split(','))
            bb = tuple(int(x) for x in b.split(','))
            for k in range(2, len(aa)+1):
                for ix in combinations(range(len(aa)), k):
                    g = tuple(sorted(aa[i] for i in ix))
                    h = tuple(sorted(bb[i] for i in ix))
                    assert ma.get(g, h) == h, ('inconsistent group map', g)
                    ma[g] = h
    return pairs, ma


for ex, limits, expected in [('U1', (27, 30), 8), ('U2', (68, 73), 12)]:
    pairs, parsed_ma = table_map(*limits)
    assert len(pairs) == expected
    A, B, a, b, ma, exp, unit, tr = maps.specification(ex)
    assert all(any(g in r for r in A['rs']) and any(h in r for r in B['rs'])
               for g, h in pairs)
    assert all(ma[g] == h for g, h in parsed_ma.items())
    extra = {a('uu'): b('pp'), a('uuv'): b('ppq')}
    if ex == 'U1':
        extra.update({a('xx'): b('XX'), a('xy'): b('XY')})
    assert parsed_ma | extra == ma
    print('PASS every entry and every induced subgroup map:', ex, len(pairs), 'pairs', flush=True)

# Parse all twelve entries of the unit map, including repeated groups.
def word_family(s, alphabet):
    if s == r'\varnothing':
        return ()
    return ind.family(tuple(sorted(alphabet[c] for c in word)) for word in s.split(','))


A, B, a, b, ma, exp, old_unit, tr = maps.specification('U2')
new_unit = {}
for line in lines[56:62]:
    cs = cells(line)
    for s, t in zip(cs[::2], cs[1::2]):
        ss = word_family(s, {'x':161, 'y':90})
        tt = word_family(t, {'z':286, 't':20})
        assert ss not in new_unit
        new_unit[ss] = tt
assert len(new_unit) == 12 and new_unit == old_unit
for f in new_unit:
    assert {new_unit[h] for h in ind.lower_covers(f)} == ind.lower_covers(new_unit[f])
print('PASS twelve-state unit table and all its lower covers', flush=True)

# Recheck the full maps, admissibility, units and packing using the reused checker.
for ex in ['U1', 'U2']:
    maps.map_check(ex)

# Audit complete coverage and sums in the saved exhaustive cover checks.
for ex, total_families, total_covers in [('U1',11873,77249), ('U2',515623,4809374)]:
    files = [OLD/'U1_covers.log'] if ex == 'U1' else [OLD/f'U2_covers_{i}.log' for i in range(5)]
    chunks = []
    for path in files:
        first = path.read_text().splitlines()[0].split()
        assert first[0] == ex and first[-2:] == ['all','pass']
        chunks.append(tuple(int(first[i]) for i in (3,4,6,8)))
    assert chunks[0][0] == 0 and chunks[-1][1] == total_families
    assert all(x[1] == y[0] for x,y in zip(chunks,chunks[1:]))
    assert sum(c[2] for c in chunks) == total_families
    assert sum(c[3] for c in chunks) == total_covers
    print('PASS saved exhaustive cover coverage:', ex, total_families, total_covers, flush=True)

# Fresh small certificates for the two cardinality types and the common atom.
K = ind.family([(1,1),(1,1,2)])
bs = ind.branch(K)
counts = [sum((atom,) in ind.lower_covers(f) for f in bs if ind.rank(f)==2)
          for atom in [(1,1),(1,2)]]
assert len(bs) == 7 and counts == [3,2]
assert len(ind.local_families((1,1,1,2))) == 7
assert len(ind.local_families((1,1,1,1,2))) == 12
assert len(ind.local_families((1,2,3,4))) == 15
assert 7*15*5**5 == 328125 and 12*5**6 == 187500
assert 328125+187500-2 == 515623
print('PASS Step 1 local certificates and branch formulas', flush=True)
print('ALL AUDITS PASS; elapsed seconds', time.monotonic()-started, flush=True)
