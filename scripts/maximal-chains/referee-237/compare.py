import json, re
T = {}
for line in open('../REQ-236/C_table.md'):
    if not re.match(r'^\| \d', line): continue
    c = [x.strip() for x in line.strip().strip('|').split('|')]
    lam = tuple(int(a) for a in c[1].split(','))
    T[lam] = dict(n=int(c[0]), C=int(c[2]), elems=c[4], chains=c[5], mu=c[6], O=c[7], OmC=c[8])
bad = 0; cnt = 0
for l in open('def_le8.jsonl'):
    d = json.loads(l); lam = tuple(d['lam']); t = T[lam]; cnt += 1
    for key, mine, theirs in [('C', d['C'], t['C']), ('elems', d['elems'], int(t['elems'])), ('mu', d['mu'], int(t['mu'])), ('Zm1', d['Zm1'], t['mu']), ('Z2', d['Z2'], t['elems'] if d['Z2'] is not None else None)]:
        if theirs is None: continue
        if str(mine) != str(theirs):
            bad += 1; print('MISMATCH', lam, key, mine, theirs)
print('mass<=8 shapes compared:', cnt, 'mismatches:', bad)
bad = 0; cnt = 0
for l in open('orb_le9.jsonl'):
    d = json.loads(l); lam = tuple(d['lam']); t = T.get(lam)
    if t is None or t['O'] in ('', '—', '-'): print('no O for', lam); continue
    cnt += 1
    if str(d['O']) != t['O']: bad += 1; print('O MISMATCH', lam, d['O'], t['O'])
    if str(d['O'] - t['C']) != t['OmC']: bad += 1; print('O-C MISMATCH', lam)
print('O compared:', cnt, 'mismatches:', bad)
