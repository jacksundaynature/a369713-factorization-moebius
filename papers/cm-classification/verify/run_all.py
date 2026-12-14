"""Run every current checker sequentially; retain all output and one summary.

The integral supplement needs SymPy. Other checkers use the standard library.
Archived integer/Morse files are libraries imported by that supplement.
"""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CHECKS = [
    ('legacy definitions', '../check_definitions.py', 'legacy_definition_replay.log'),
    ('legacy global', '../check_global82.py', 'legacy_global_replay.log'),
    ('core', 'verify.py', 'core_direct_replay.log'),
    ('recursive', 'check_recursive.py', 'recursive_replay.log'),
    ('definitions', 'check_definitions.py', 'definition_replay.log'),
    ('global', 'check_global82.py', 'global_8_2.log'),
    ('integral', 'check_integral_maxima.py', 'integral_maxima_replay.log'),
    ('editorial', 'audit_manuscript.py', 'editorial_replay.log'),
]

def main():
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    os.chdir(ROOT)
    # The host rejected setrlimit; use an in-process resident-memory watchdog.
    # It stops at 3 GiB, leaving headroom below the task's 4 GB ceiling.
    wrapper = """
import os, resource, runpy, sys, threading, time
from pathlib import Path
factor = 1 if sys.platform == 'darwin' else 1024
limit = 3 * 1024**3
stop = threading.Event()
def peak():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * factor
def guard():
    while not stop.wait(0.05):
        if peak() >= limit:
            print('FAIL memory guard; peak_rss_bytes=' + str(peak()), flush=True)
            os._exit(99)
threading.Thread(target=guard, daemon=True).start()
script = sys.argv[1]
sys.argv = [script]
sys.path.insert(0, str(Path(script).parent))
try:
    runpy.run_path(script, run_name='__main__')
finally:
    stop.set()
    print('RESOURCE peak_rss_bytes=' + str(peak()), flush=True)
    if peak() >= limit:
        os._exit(99)
"""
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    start = time.perf_counter()
    results = []
    with (ROOT / 'verification_summary.txt').open('w') as summary:
        summary.write('Current sequential replay; elapsed times in seconds.\n')
        summary.write('Resident-memory watchdog: 3 GiB; peaks logged for every child.\n')
        summary.write('No operating-system hard memory ceiling is claimed.\n')
        summary.write('No Lean run. Archival libraries run through the integral checker.\n')
        for label, script, log in CHECKS:
            command = [sys.executable, '-B', '-c', wrapper, 'verify/' + script]
            print('Running', label, flush=True)
            tick = time.perf_counter()
            with (ROOT / log).open('w') as output:
                done = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, env=env)
            elapsed = time.perf_counter() - tick
            status = 'PASS' if done.returncode == 0 else 'FAIL'
            results.append((label, status, done.returncode, elapsed))
            summary.write('\nCOMMAND: python3 -B verify/' + script + '\n')
            summary.write((ROOT / log).read_text())
            summary.write(f'RESULT: {status}; exit={done.returncode}; seconds={elapsed:.3f}\n')
            summary.flush()
        lines = ['Consolidated verification summary', 'Checker | Status | Exit | Seconds']
        lines += [f'{name} | {status} | {code} | {seconds:.3f}'
                  for name, status, code, seconds in results]
        success = all(code == 0 for _, _, code, _ in results)
        lines.append(f'OVERALL {"PASS" if success else "FAIL"}; total seconds={time.perf_counter()-start:.3f}')
        report = '\n'.join(lines) + '\n'
        summary.write('\n' + report)
    print(report, end='', flush=True)
    return 0 if success else 1

if __name__ == '__main__':
    sys.exit(main())
