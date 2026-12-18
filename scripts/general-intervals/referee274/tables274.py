"""Recompute the rows of ANS-274 Section 4.2 (scalar representatives) from the definitions:
profile, number of realizations r, |Aut|, |local gluings|, plus sum-free / reduced / not value-injective /
no Proposition 2.6 splitting. Also all 69 representatives of codex/REQ-274/types_*.json (vector models):
aut / simple / realization-preserving / local counts compared with the stored numbers.
usage: python3 tables274.py ANS-file types_dir"""
import sys, re, json, time, resource
from core import *

T0 = time.time()
ORD = {r'C_2\wr V_4': 64, r'S_3\times C_2': 12, r'C_2^3': 8, r'D_8': 8, r'C_2': 2, r'C_2^2': 4, '1': 1,
       r'C_2^2\wr C_2': 32, r'S_4\times C_2': 48, r'D_8\times C_2': 16, r'S_3\times C_2^2': 24,
       r'S_3\wr C_2': 72, r'S_3': 6, r'S_4\wr C_2': 1152, r'(S_3\wr C_2)\times C_2': 144,
       r'(S_3\wr C_2)\times S_4': 1728}


def parse_vals(s):
    out = []
    for tok in s.split(','):
        tok = tok.strip()
        if '^' in tok:
            v, k = tok.split('^')
            out += [(int(v),)] * int(k)
        else:
            out.append((int(tok),))
    return out


def stats(P):
    auts = isomorphisms(P, P)
    RP = {key(cl for cl in R if len(cl) >= 2) for R in P.reals}
    sp = rp = loc = 0
    for a in auts:
        psi = psi_of_iso(P, P, a)
        if psi is None:
            continue
        sp += 1
        if {key(psi[g] for g in R) for R in RP} == RP:
            rp += 1
        if is_local(P, P, psi):
            loc += 1
    return len(auts), sp, rp, loc


if __name__ == '__main__':
    mism = 0
    txt = open(sys.argv[1]).read()
    rows = re.findall(r'^\| ([TUV]\d+) \| \\\((.*?)\\\) \| \\\((.*?)\\\) \| \\\((.*?)\\\) \| (\d+) \| \\\((.*?)\\\) \|(.*)$', txt, re.M)
    print('rows parsed', len(rows))
    for name, Ws, ys, prof, r, G, rest in rows:
        W, y = parse_vals(Ws), parse_vals(ys)
        P = Interval(W, y, 1)
        rs = dict(P.rank_sizes())
        pr = (rs.get(1), rs.get(2), rs.get(3))
        na, sp, rp, loc = stats(P)
        Lm = re.search(r'\\\((.*?)\\\)', rest)
        Ls = Lm.group(1) if Lm else G
        Lord = na if Ls == 'G' else ORD[Ls]
        exp = (tuple(int(t) for t in prof.split(',')), int(r), ORD[G], Lord)
        got = (pr, len(P.reals), na, loc)
        flags = (P.sumfree, P.reduced, not P.value_injective(), len(splittings(P)) == 0, max(P.rank) == 4)
        ok = exp == got and all(flags)
        if not ok:
            mism += 1
        print(name, 'OK' if ok else 'MISMATCH', 'exp', exp, 'got', got, 'sp', sp, 'rp', rp, 'flags', flags, flush=True)

    # all 69 stored representatives (vector models)
    for shp in ['33', '322', '2222']:
        for x in json.load(open('%s/types_%s.json' % (sys.argv[2], shp))):
            W = [tuple(v) for v in x['W']]
            y = [tuple(v) for v in x['y']]
            P = Interval(W, y, len(W[0]))
            na, sp, rp, loc = stats(P)
            exp = (x['aut'], x['simple'], x['real'], x['local'])
            got = (na, sp, rp, loc)
            flags = (P.sumfree, P.reduced, not P.value_injective())
            ok = exp == got and all(flags)
            if not ok:
                mism += 1
            print('JSON', shp, x['id'], 'OK' if ok else 'MISMATCH', exp, got, flags, flush=True)
    print('MISMATCHES', mism, 'SECONDS', round(time.time() - T0, 2),
          'MAXRSS', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
