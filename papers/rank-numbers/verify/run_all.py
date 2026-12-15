#!/usr/bin/env python3
"""Sequential replay, with one public PASS/FAIL line per check.

    python3 verify/run_all.py          # fast mode (default; target under ten minutes)
    python3 verify/run_all.py --full   # every check, with the larger ranges

Fast mode runs every check, but `rows` (mass <= 22), `twocolour` (a, b <= 50) and
`wy_onecolour` (a <= 80) in smaller ranges than full mode (mass <= 30, a, b <= 100,
a <= 120).  The summary states the mode; a smaller range is never reported as the
larger one.  FULL_ONLY lists checks run only with --full (currently none).
"""
from pathlib import Path
import json, subprocess, sys, time

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ['rows', 'onecolour', 'twocolour', 'top', 'bottom', 'sharpness',
          'wy_small', 'wy_mass', 'wy_onecolour', 'audit']
FULL_ONLY = []
full = '--full' in sys.argv[1:]
selected = [c for c in CHECKS if full or c not in FULL_ONLY]
skipped = [c for c in CHECKS if c not in selected]
summary = ROOT / ('verification_summary_full.txt' if full else 'verification_summary.txt')
started = time.monotonic()
passed = True
maxpeak = 0
with summary.open('w') as log:
    log.write('Exact standalone replay; Python ' + sys.version.split()[0] + '\n')
    log.write('Mode: ' + ('FULL (every check, larger ranges)' if full else 'FAST (default)') + '\n')
    log.write('No Lean run. Peaks are self-reported by resource.getrusage of each child process.\n')
    log.flush()
    for check in selected:
        cmd = [sys.executable, str(ROOT / 'verify' / 'verify.py'), check] + (['--full'] if full else [])
        proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        ok = proc.returncode == 0
        passed &= ok
        output = proc.stdout.strip()
        try:
            meta = json.loads(output)
            elapsed = meta.get('seconds', 0)
            peak = meta.get('peak_rss_bytes', 0)
            maxpeak = max(maxpeak, peak)
        except ValueError:
            elapsed = peak = 0
        line = ('PASS' if ok else 'FAIL') + ' ' + check + ' seconds=' + str(elapsed) + ' peak_bytes=' + str(peak)
        print(line, flush=True)
        log.write(line + '\n' + output + '\n')
        if proc.stderr:
            log.write(proc.stderr.replace(str(ROOT), '.'))
        log.flush()
    for check in skipped:
        line = 'NOT RUN ' + check + ' (full mode only; run with --full)'
        print(line, flush=True)
        log.write(line + '\n')
    elapsed = round(time.monotonic() - started, 3)
    line = ('OVERALL ' + ('PASS' if passed else 'FAIL') + ' mode=' + ('full' if full else 'fast')
            + ' checks_run=' + str(len(selected)) + ' of ' + str(len(CHECKS))
            + ' seconds=' + str(elapsed) + ' peak_bytes=' + str(maxpeak))
    print(line, flush=True)
    log.write(line + '\n')
    if not full:
        log.write('Fast-mode target under 600 seconds: ' + ('MET' if elapsed < 600 else 'NOT MET') + '\n')
sys.exit(0 if passed else 1)
