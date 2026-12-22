"""python3 states.py OUT : for every type of OUT/types.txt (output of run.sh) with a value of multiplicity >= 3 one line "type|hI|file:line|state" (input of marks).
An element of type Delta needs the group ccc, so the other types have none."""
import sys, collections
O = sys.argv[1]; need = collections.defaultdict(dict)
for ln in open(f'{O}/types.txt'):
    a = ln.rstrip('\n').split('|'); f, l = a[7].split(':'); n, d = map(int, f[1:].split('-'))
    if d <= n - 2: need[f][int(l)] = (a[1], a[2])
for f in sorted(need):
    for i, ln in enumerate(open(f'{O}/states/{f}.txt'), 1):
        if i in need[f] and max(map(int, ln.split('|')[0].split())) >= 3: sys.stdout.write('|'.join(need[f][i]) + f'|{f}:{i}|' + ln)
