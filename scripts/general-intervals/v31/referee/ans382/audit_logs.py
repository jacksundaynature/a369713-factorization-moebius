"""Independently total the saved search counters quoted in Section 36."""
import ast
from collections import Counter
import io
from pathlib import Path
import tokenize

ROOT = Path('../../author')

def load(names):
    out = Counter()
    for name in names:
        for line in (ROOT / name).read_text().splitlines():
            first, sep, tail = line.partition(' ')
            if not sep or not first.isdigit():
                continue
            if not tail.startswith('('):
                out[tail] += int(first)
                continue
            depth = 0
            for tok in tokenize.generate_tokens(io.StringIO(tail).readline):
                if tok.type == tokenize.OP and tok.string in ('(', '[', '{'):
                    depth += 1
                elif tok.type == tokenize.OP and tok.string in (')', ']', '}'):
                    depth -= 1
                    if depth == 0:
                        out[ast.literal_eval(tail[:tok.end[1]])] += int(first)
                        break
    return out

def total(counter, pred):
    return sum(n for k, n in counter.items() if isinstance(k, tuple) and pred(k))

def follows(k, label, value):
    return label in k and k[k.index(label) + 1] == value

def checked(label, value, expected):
    assert value == expected, (label, value, expected)
    print(label, value, 'PASS', flush=True)

ah = load(['testAH_1.log', 'testAH_2.log', 'testAH_C.log'])
checked('AH random presentations', ah['presentations'], 3361)
checked('AH equal non-fourth-power cases', total(ah, lambda k: k[1:4] == ('L', 'equal sums', 'other')), 29407)
checked('AH such cases with non-simple simple-family image', total(ah, lambda k: k[1:5] == ('L', 'equal sums', 'other', 'not memberwise')), 8095)
checked('AH unequal-sum DIFF', total(ah, lambda k: k[1:3] == ('L', 'different sums') and k[-1] == 'DIFF'), 16365)
checked('AH fourth-power DIFF', total(ah, lambda k: k[1] == 'L' and 'zzzz' in k and k[-1] == 'DIFF'), 91045)
checked('AH kernel T4a with units', total(ah, lambda k: k[1:4] == ('T', 'uu,uuu kernel', 'units')), 4974)
checked('AH kernel T4a with units and multiple realizations', total(ah, lambda k: k[1:4] == ('T', 'uu,uuu kernel', 'units') and follows(k, 'realizations>1', True)), 351)
checked('AH census kernel T4a', total(ah, lambda k: k[:3] == ('C', 'T', 'uu,uuu kernel')), 8)
ad = load(['testAD_1.log', 'testAD_2.log'])
checked('AD random moves', ad[('random', 'move')], 21132)
checked('AD random collisions', total(ad, lambda k: k[0] == 'random' and follows(k, '(C2) fails', True)), 126)
ac = load(['testAC.log'])
checked('AC presentations', total(ac, lambda k: True), 21)
checked('AC not single B-prime', total(ac, lambda k: k[0] == 'not B'), 9)
al = load(['testAL_1.log', 'testAL_2.log'])
checked('AL unit cases', total(al, lambda k: k[0] == 'C2' and k[2] == 'units'), 7949)
checked('AL multiple realizations', total(al, lambda k: k[0] == 'C2' and k[2] == 'units' and follows(k, 'realizations>1', True)), 681)
checked('AL unit collisions', total(al, lambda k: k[0] == 'C2' and k[2] == 'units' and k[4] != 'none'), 22)
ak = load(['testAK_1.log', 'testAK_2.log'])
bad = lambda k: k[:2] == ('R', 'units') and follows(k, "single (B')", False)
checked('AK unit cases not single B-prime', total(ak, bad), 184)
checked('AK positive remaining gluing', total(ak, lambda k: bad(k) and follows(k, 'rest', 'gluing')), 171)
checked('AK non-separated', total(ak, lambda k: bad(k) and follows(k, 'separated', False)), 3)
checked('AK no tested remaining factorization', total(ak, lambda k: bad(k) and follows(k, 'rest', 'neither')), 10)
akc = load(['testAK_C.log'])
checked('AK census cases', total(akc, lambda k: k[0] == 'C'), 29)
checked('AK census with units', total(akc, lambda k: k[:2] == ('C', 'units')), 8)
am = load(['testAM_1.log', 'testAM_2.log', 'testAM_C.log'])
checked('AM qualifying groups', total(am, lambda k: k[1] == 'isomorphism with a<g> not simple'), 2598)
checked('AM qualifying groups with several realizations', total(am, lambda k: k[1] == 'isomorphism with a<g> not simple' and follows(k, 'realizations>1', True)), 24)
checked('AM controls with other collision', total(am, lambda k: k[1] == 'control' and k[2].startswith('OTHER')), 1967)
checked('AM controls with C2', total(am, lambda k: k[1:3] == ('control', 'none')), 166)
an = load(['testAN_1.log', 'testAN_2.log'])
checked('AN positive C3 checks', total(an, lambda k: k[1] == 'C1,C2 hold; C3' and k[2]), 297)
checked('AN control C3 checks', total(an, lambda k: k[1] == 'control: C1,C2 hold; C3' and k[2]), 2556)
print('PASS: saved totals; no legacy random or census search executed')
