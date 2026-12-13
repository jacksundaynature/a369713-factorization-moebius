"""Run disjoint exhaustive batches, each with a 14-minute hard timeout."""
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
for start, stop in ((0, 10000), (10000, 20000), (20000, 30000), (30000, 39642)):
    command = [sys.executable, 'audit.py', 'fine', '--start', str(start), '--stop', str(stop)]
    print('RUN', ' '.join(command), flush=True)
    with (root / f'fine_{start:05d}_{stop:05d}.log').open('w') as log:
        result = subprocess.run(command, cwd=root, stdout=log, stderr=subprocess.STDOUT, timeout=840)
    print('EXIT', result.returncode, start, stop, flush=True)
    if result.returncode:
        sys.exit(result.returncode)
