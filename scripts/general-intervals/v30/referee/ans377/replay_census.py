"""Bounded fresh replay of capped isomorphism counts and pair witnesses.

This uses the author's libraries, unlike check80.py/check_outliers.py.
Progress and all writes stay in the assigned working directory.
"""
import json
import signal
import sys
import time
from collections import Counter
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path('../../author')
sys.path.insert(0, str(ROOT))
from crit import Diag, Sys, isos, canon, shape, hypstar, isform, crit

def alarm_handler(signum, frame):
    raise TimeoutError('bounded run')
signal.signal(signal.SIGALRM, alarm_handler)
signal.alarm(56)
rows = [json.loads(line) for part in range(2)
        for line in (ROOT / f'AA_{part}.jsonl').read_text().splitlines()]
progress = Path('replay_progress.jsonl')
prior = [json.loads(line) for line in progress.read_text().splitlines()] if progress.exists() else []
done = {(d['rec'], d['key']) for d in prior}
start = time.monotonic()
try:
    with progress.open('a') as out:
        for row in rows:
            if (row['rec'], row['key']) in done:
                continue
            if time.monotonic() - start > 52:
                break
            A, B = (Diag(*p) for p in row['W'])
            maps = isos(A, B, 200)
            assert len(A.D) == row['fam'] and len(maps) == row['isos']
            witness = None
            for a in maps:
                X, Y, psi = canon(A, B, a)
                ns = all(shape(g) for g in X | Y) and not (hypstar(A, X) + hypstar(B, Y))
                if ns:
                    assert isform(A, B, a, X, Y, psi)
                    witness = 'Nstar with direct formula'
                    break
                if crit(Sys(A, frozenset()), Sys(B, frozenset()), a)[0]:
                    witness = 'Bprime criterion'
                    break
            positive = any(row['c'].get(k) for k in ('N*&B', 'N*', 'B'))
            assert (witness is not None) == positive
            out.write(json.dumps({'rec': row['rec'], 'key': row['key'],
                                  'maps': len(maps), 'cap': len(maps) == 200,
                                  'witness': witness}) + '\n')
            out.flush()
except TimeoutError:
    print('Stopped at bounded runtime; completed records retained.', flush=True)
finally:
    signal.alarm(0)
records = [json.loads(line) for line in progress.read_text().splitlines()]
print(json.dumps({'records_replayed': len(records), 'maps_reenumerated': sum(d['maps'] for d in records),
                  'witnesses': dict(Counter(d['witness'] for d in records)),
                  'elapsed_seconds': round(time.monotonic() - start, 3)}), flush=True)
