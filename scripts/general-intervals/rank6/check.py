"""check.py types OUT R    records sorted by type hash -> one line per type; states of equal type hash must have equal canonical forms
check.py buckets OUT    states of all types that share the interval invariant hI with another type -> groups for "tdiag c"
check.py summary OUT    tables and checksums"""
import sys, os, glob, hashlib, subprocess, threading, collections
from itertools import groupby
cmd, O = sys.argv[1], sys.argv[2]
def recs(f):
    for ln in open(f): yield ln.rstrip('\n').split('|')      # n | type hash | hI | hD | |I| | |D| | #R | file:line
def fetch(refs):
    """state lines for a list of refs (each file is read once)"""
    need = collections.defaultdict(dict)
    for r in refs: f, l = r.split(':'); need[f][int(l)] = r
    out = {}
    for f, S in need.items():
        for i, ln in enumerate(open(f'{O}/states/{f}.txt'), 1):
            if i in S: out[S[i]] = ln
    assert len(out) == len(set(refs)); return out
if cmd == 'types':
    dup, ns, nt = [], 0, 0
    with open(f'{O}/types.tmp', 'w') as o:
        for th, g in groupby(recs(f'{O}/records.txt'), key=lambda a: a[1]):
            g = list(g); ns += len(g); nt += 1
            assert len({tuple(a[:7]) for a in g}) == 1, 'equal type hash, different record'
            o.write('|'.join(g[0]) + '\n')
            if len(g) > 1: dup.append((th, [a[7] for a in g]))
    L = fetch([r for _, v in dup for r in v])
    p = subprocess.Popen(['./tdiag', 'f', sys.argv[3]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    def feed():
        for _, v in dup:
            for r in v: p.stdin.write(L[r])
        p.stdin.close()
    threading.Thread(target=feed).start()
    for th, v in dup:
        F = [p.stdout.readline() for _ in v]
        assert F[0].split('|')[1] == th and all(x == F[0] for x in F), 'two types share a hash'
    assert p.stdout.readline() == '' and p.wait() == 0
    nc = sum(int(open(e).read().split()[-1]) for e in glob.glob(f'{O}/types/*.err'))
    print(f'states {ns}, types {nt}; {len(dup)} types occur more than once ({sum(len(v) for _, v in dup)} states), equal canonical forms in every case; '
          f'states with a collision of the lookup hash of interval classes: {nc}')
elif cmd == 'buckets':
    B = collections.defaultdict(list)
    for a in recs(f'{O}/types.txt'): B[a[2]].append(a[7])
    G = sorted((v for v in B.values() if len(v) > 1), key=lambda v: (-len(v), v)); del B
    refs = [r for v in G for r in v]; L = fetch(refs); idx = {}
    with open(f'{O}/cmp/reps.txt', 'w') as o:
        for i, r in enumerate(refs, 1): idx[r] = i; o.write(L[r])
    for c in range(0, len(G), 5000):
        with open(f'{O}/cmp/g{c//5000:03d}.txt', 'w') as o:
            for v in G[c:c+5000]: o.write(' '.join(f'{O}/cmp/reps.txt:{idx[r]}' for r in v) + '\n')
    print(f'groups {len(G)}, types in them {len(refs)}')
else:
    S, T, H, VI = collections.Counter(), collections.Counter(), collections.defaultdict(set), 0
    for f in glob.glob(f'{O}/states/s*-*.txt'):
        n, d = map(int, os.path.basename(f)[1:-4].split('-')); S[n, d] = sum(1 for _ in open(f))
    sh = hashlib.sha256()
    for a in recs(f'{O}/types.txt'):
        n, d = map(int, a[7].split(':')[0][1:].split('-')); T[n, d] += 1; H[a[2]].add(n); VI += a[4] == a[5]
        sh.update((a[1] + '\n').encode())
    hs = hashlib.sha256(''.join(h + '\n' for h in sorted(H)).encode()).hexdigest()
    reps = {i: a for i, a in enumerate((ln.split('|')[0] for ln in open(f'{O}/cmp/reps.txt')), 1)}
    gr = cl = bad = want = 0; split = collections.Counter(); extra = collections.Counter()
    for f in sorted(glob.glob(f'{O}/cmp/g*.txt')):
        want += sum(1 for _ in open(f))
        for ln in open(f[:-4] + '.out'):
            w = ln.split()
            if w[0] == 'groups': gr += int(w[1]); cl += int(w[4]); bad += int(w[6])
            if w[0] == 'SPLIT': split[len(w) - 1] += 1
    assert gr == want
    assert sum(S.values()) == sum(1 for _ in open(f'{O}/records.txt'))      # every state has a record
    ns = sorted({n for n, _ in S}); D = max(ns)
    print('| \\|W\\| | states | types |\n|---|---|---|')
    for n in ns: print(f'| {n} | {sum(S[n, d] for d in range(1, n + 1)):,} | {sum(T[n, d] for d in range(1, n + 1)):,} |')
    print(f'| all | {sum(S.values()):,} | {sum(T.values()):,} |\n')
    print('Types by |W| (rows) and number d of different values (columns):\n\n| \\|W\\| | ' + ' | '.join(map(str, range(1, D + 1))) + ' |\n|' + '---|' * (D + 1))
    for n in ns: print(f'| {n} | ' + ' | '.join(f'{T[n, d]:,}' if d <= n else '' for d in range(1, D + 1)) + ' |')
    print(f'\ntypes with |I| = |D|: {VI:,}')
    print(f'values of hI: {len(H):,}; groups with at least two types: {gr:,}, diagram classes in them {cl:,}, groups with 2, 3, ... diagram classes {dict(sorted(split.items()))}')
    print(f'isomorphism classes of diagrams: {len(H) - gr + cl:,}; pairs of non-isomorphic diagrams with isomorphic intervals: {bad}')
    print(f'SHA-256 of the sorted type hashes (one per line): {sh.hexdigest()}\nSHA-256 of the sorted values of hI (one per line): {hs}')
